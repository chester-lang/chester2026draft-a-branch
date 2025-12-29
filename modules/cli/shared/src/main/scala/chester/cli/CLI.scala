package chester.cli

import scala.language.experimental.genericNumberLiterals

import chester.core.{AST, CST, StmtAST}
import chester.error.*
import chester.reader.{CharReader, FileNameAndContent, ParseError, Parser, Source, Tokenizer}
import chester.backend.TypeScriptBackend
import chester.backend.GoBackend
import chester.tyck.{CoreTypeChecker, ElabConstraint, ElabContext, ElabHandlerConf, ElabProblem, Elaborator, substituteSolutions}
import chester.error.VectorReporter
import chester.interop.typescript.TypeScriptToChester
import chester.interop.golang.GoToChester
import chester.syntax.TypeScriptDeclParser
import chester.tyck.{JSImportSignature, JSImportSignature as JSImportSupport, GoImportSignature}
import chester.transform.EffectCPS
import chester.utils.doc.DocConf
import chester.utils.elab.ProceduralSolverModule
import chester.utils.io.*
import chester.utils.term.*
import chester.utils.term.InputStatus.Complete
import chester.utils.term.{EndOfFile, LineRead, ReadLineResult, StatusError, UserInterrupted}

import scala.collection.mutable

class CLI[F[_]](using runner: Runner[F], terminal: Terminal[F], io: IO[F]) {
  private given DocConf = DocConf.Default
  private val TypeCommand = "^:(t|type)(?:\\s+(.*))?$".r
  private val LoadCommand = "^:(l|load)(?:\\s+(.*))?$".r

  private case class ReplState(loaded: Vector[String]) {
    def withLoaded(code: String): ReplState = copy(loaded = loaded :+ code)
    def combineInput(input: String): String = {
      if loaded.isEmpty then input
      else s"{\n${(loaded :+ input).mkString("\n")}\n}"
    }
  }

  private val EmptyState = ReplState(Vector.empty)

  private object ReplInfo extends TerminalInfo {
    override def checkInputStatus(input: String): InputStatus = Complete
    override val defaultPrompt: fansi.Str = fansi.Str("chester> ")
    override val continuationPrompt: fansi.Str = fansi.Str("... ")
  }

  private final case class ModuleMeta(depends: Vector[String])

  private final case class ModuleLoadResult(
      csts: Vector[CST],
      mainIndex: Int,
      mainSource: Source,
      jsImportSpecifiers: Set[String],
      goImportSpecifiers: Set[String]
  )

  private def renderProblems(problems: Seq[Problem], source: Source): Seq[String] = {
    val reader = source.readContent.toOption
      .map(content => SourceReader.fromFileContent(FileContent(content, source.offset)))
      .getOrElse(SourceReader.empty)
    problems.map(p => p.renderDoc(using summon[DocConf], reader).toString)
  }

  private def parentDir(path: io.Path): io.Path = {
    val pathStr = io.pathOps.asString(path)
    val idx = pathStr.lastIndexOf('/')
    if idx <= 0 then io.pathOps.of(".") else io.pathOps.of(pathStr.take(idx))
  }

  private def parseCst(source: Source): Either[Seq[String], CST] = {
    given parseReporter: VectorReporter[ParseError] = new VectorReporter[ParseError]()
    val parsed = for {
      chars <- CharReader.read(source)
      tokens <- Tokenizer.tokenize(chars)
    } yield Parser.parseFile(tokens)

    val parseProblems = parseReporter.getReports
    if parseProblems.nonEmpty then Left(renderProblems(parseProblems, source))
    else {
      parsed match
        case Left(err)  => Left(renderProblems(Seq(err), source))
        case Right(cst) => Right(cst)
    }
  }

  private def parsePackageImportName(elem: CST): Option[String] = elem match
    case CST.SeqOf(elements, _) =>
      val elems = elements.toVector
      elems.headOption match
        case Some(CST.Symbol("import", _)) =>
          if elems.exists { case CST.StringLiteral(_, _) => true; case _ => false } then None
          else parseDottedName(elems.drop(1))
        case _ => None
    case _ => None

  private def parseDottedName(parts: Vector[CST]): Option[String] = {
    if parts.isEmpty then None
    else {
      val names = mutable.ArrayBuffer.empty[String]
      var expectName = true
      var ok = true
      parts.foreach {
        case CST.Symbol(".", _) =>
          if expectName then ok = false
          else expectName = true
        case CST.Symbol(name, _) =>
          if !expectName && names.nonEmpty then ok = false
          else {
            names += name
            expectName = false
          }
        case _ =>
          ok = false
      }
      if ok && names.nonEmpty && !expectName then Some(names.mkString(".")) else None
    }
  }

  private def stripPackageImports(cst: CST): (CST, Vector[String]) = cst match
    case CST.Block(elements, tail, span) =>
      val kept = Vector.newBuilder[CST]
      val imports = Vector.newBuilder[String]
      elements.foreach { elem =>
        parsePackageImportName(elem) match
          case Some(name) => imports += name
          case None       => kept += elem
      }
      val (newTail, tailImports) = tail match
        case Some(t) =>
          parsePackageImportName(t) match
            case Some(name) => (None, Vector(name))
            case None       => (Some(t), Vector.empty)
        case None => (None, Vector.empty)
      (CST.Block(kept.result(), newTail, span), imports.result() ++ tailImports)
    case other =>
      (other, Vector.empty)

  private def collectJSImportSpecifiers(cst: CST): Set[String] = {
    def walk(node: CST): Vector[String] = node match
      case CST.Block(elements, tail, _) =>
        elements.flatMap(walk) ++ tail.toVector.flatMap(walk)
      case CST.SeqOf(elements, _) =>
        val elems = elements.toVector
        val here =
          if elems.headOption.exists { case CST.Symbol("import", _) => true; case _ => false }
          then elems.collectFirst { case CST.StringLiteral(mod, _) => mod }.toVector
          else Vector.empty
        here ++ elems.flatMap(walk)
      case CST.Tuple(elements, _) =>
        elements.flatMap(walk)
      case CST.ListLiteral(elements, _) =>
        elements.flatMap(walk)
      case _ => Vector.empty
    walk(cst).toSet
  }

  private def sexpList(cst: CST): Vector[CST] = cst match
    case CST.SeqOf(elements, _) => elements.toVector
    case CST.Tuple(elements, _) =>
      if elements.length == 1 then sexpList(elements.head) else elements
    case CST.Block(elements, tail, _) =>
      tail.map(sexpList).getOrElse(elements)
    case other => Vector(other)

  private def nameFromCst(cst: CST): Option[String] = cst match
    case CST.Symbol(name, _)         => Some(name)
    case CST.StringLiteral(value, _) => Some(value)
    case _                           => None

  private def extractModuleMeta(cst: CST): ModuleMeta = {
    val top = sexpList(cst) match
      case head +: tail if nameFromCst(head).contains("module") => tail
      case other                                                => other

    val depends = top.flatMap { entry =>
      sexpList(entry) match
        case head +: rest if nameFromCst(head).exists(k => k == "depends" || k == "requires") =>
          rest.flatMap(nameFromCst)
        case _ => Vector.empty
    }

    ModuleMeta(depends.distinct)
  }

  private def parseModuleMeta(content: String, sourceName: String): Either[Seq[String], ModuleMeta] = {
    val source = Source(FileNameAndContent(sourceName, content))
    parseCst(source).map(extractModuleMeta)
  }

  private def loadModuleMeta(root: io.Path): F[ModuleMeta] = {
    val metaPath = io.pathOps.join(root, "module.sexp")
    IO.exists(metaPath).flatMap { exists =>
      if !exists then Runner.pure(ModuleMeta(Vector.empty))
      else {
        IO.readString(metaPath).flatMap { content =>
          parseModuleMeta(content, io.pathOps.asString(metaPath)) match
            case Left(errors) =>
              printLines(errors, toStderr = true).map(_ => ModuleMeta(Vector.empty))
            case Right(meta) =>
              Runner.pure(meta)
        }
      }
    }
  }

  private def resolveDependencyPath(
      dep: String,
      baseRoot: io.Path,
      searchRoots: Vector[io.Path]
  ): F[Option[io.Path]] = {
    val depPath = io.pathOps.of(dep)
    val candidates =
      if io.pathOps.isAbsolute(depPath) then Vector(depPath)
      else if dep.contains("/") || dep.contains("\\") then Vector(io.pathOps.join(baseRoot, dep))
      else searchRoots.map(root => io.pathOps.join(root, dep))

    findFirstExistingDir(candidates)
  }

  private def findFirstExistingDir(candidates: Vector[io.Path]): F[Option[io.Path]] = {
    candidates.foldLeft(Runner.pure[F, Option[io.Path]](None)) { (accF, candidate) =>
      accF.flatMap {
        case some @ Some(_) => Runner.pure(some)
        case None =>
          IO.exists(candidate).flatMap { exists =>
            if !exists then Runner.pure(None)
            else IO.isDirectory(candidate).map(ok => if ok then Some(candidate) else None)
          }
      }
    }
  }

  private def resolveModuleRoots(
      mainPath: io.Path,
      module: ModuleOptions
  ): F[Either[Seq[String], Vector[io.Path]]] = {
    val root = module.root.map(io.pathOps.of).getOrElse(parentDir(mainPath))
    val searchRoots = module.paths.map(io.pathOps.of)
    val errors = mutable.ArrayBuffer.empty[String]
    val roots = mutable.ArrayBuffer.empty[io.Path]
    val seen = mutable.Set.empty[String]

    def visit(moduleRoot: io.Path): F[Unit] = {
      val rootStr = io.pathOps.asString(moduleRoot)
      if seen.contains(rootStr) then Runner.pure(())
      else {
        seen += rootStr
        roots += moduleRoot
        loadModuleMeta(moduleRoot).flatMap { meta =>
          meta.depends.foldLeft(Runner.pure[F, Unit](())) { (accF, dep) =>
            accF.flatMap { _ =>
              resolveDependencyPath(dep, moduleRoot, searchRoots).flatMap {
                case Some(depRoot) => visit(depRoot)
                case None =>
                  errors += s"Cannot resolve module dependency '$dep'"
                  Runner.pure(())
              }
            }
          }
        }
      }
    }

    visit(root).map { _ =>
      if errors.nonEmpty then Left(errors.toVector) else Right(roots.toVector)
    }
  }

  private def listFilesRecursive(dir: io.Path): F[Vector[io.Path]] = {
    IO.listFiles(dir).flatMap { entries =>
      entries.foldLeft(Runner.pure[F, Vector[io.Path]](Vector.empty)) { (accF, entry) =>
        accF.flatMap { acc =>
          IO.isDirectory(entry).flatMap { isDir =>
            if isDir then listFilesRecursive(entry).map(acc ++ _)
            else Runner.pure(acc :+ entry)
          }
        }
      }
    }
  }

  private def resolvePackageFiles(pkg: String, moduleRoots: Vector[io.Path]): F[Option[Vector[io.Path]]] = {
    val relPath = pkg.split('.').filter(_.nonEmpty).mkString("/")

    def firstDir: F[Option[Vector[io.Path]]] =
      moduleRoots.foldLeft(Runner.pure[F, Option[Vector[io.Path]]](None)) { (accF, root) =>
        accF.flatMap {
          case some @ Some(_) => Runner.pure(some)
          case None =>
            val dir = io.pathOps.join(root, relPath)
            IO.exists(dir).flatMap { exists =>
              if !exists then Runner.pure(None)
              else IO.isDirectory(dir).flatMap { ok =>
                if !ok then Runner.pure(None)
                else
                  listFilesRecursive(dir).map { files =>
                    val chesterFiles = files.filter(p => io.pathOps.baseName(p).endsWith(".chester"))
                    Some(chesterFiles.sortBy(io.pathOps.asString).toVector)
                  }
              }
            }
        }
      }

    def firstFile: F[Option[Vector[io.Path]]] =
      moduleRoots.foldLeft(Runner.pure[F, Option[Vector[io.Path]]](None)) { (accF, root) =>
        accF.flatMap {
          case some @ Some(_) => Runner.pure(some)
          case None =>
            val file = io.pathOps.join(root, s"$relPath.chester")
            IO.exists(file).map { exists =>
              if exists then Some(Vector(file)) else None
            }
        }
      }

    firstDir.flatMap {
      case some @ Some(_) => Runner.pure(some)
      case None           => firstFile
    }
  }

  private def parseChesterFile(
      path: io.Path
  ): F[Either[Seq[String], (Source, CST, Vector[String], Set[String])]] = {
    IO.readString(path).map { content =>
      val pathStr = io.pathOps.asString(path)
      val source = Source(FileNameAndContent(pathStr, content))
      parseCst(source).map { cst =>
        val (stripped, packageImports) = stripPackageImports(cst)
        val jsImports = collectJSImportSpecifiers(stripped)
        (source, stripped, packageImports, jsImports)
      }
    }
  }

  private def loadModuleSources(
      mainPath: io.Path,
      module: ModuleOptions
  ): F[Either[Seq[String], ModuleLoadResult]] = {
    resolveModuleRoots(mainPath, module).flatMap {
      case Left(errors) => Runner.pure(Left(errors))
      case Right(moduleRoots) =>
        val loaded = mutable.ArrayBuffer.empty[(Source, CST)]
        val jsImports = mutable.Set.empty[String]
        val goImports = mutable.Set.empty[String]
        val queue = mutable.Queue.empty[String]
        val seenPackages = mutable.Set.empty[String]
        val seenFiles = mutable.Set.empty[String]
        val errors = mutable.ArrayBuffer.empty[String]

        def addFile(path: io.Path): F[Unit] = {
          val pathStr = io.pathOps.asString(path)
          if seenFiles.contains(pathStr) then Runner.pure(())
          else {
            parseChesterFile(path).flatMap {
              case Left(parseErrors) =>
                errors ++= parseErrors
                Runner.pure(())
              case Right((source, cst, packageImports, jsSpecs)) =>
                seenFiles += pathStr
                loaded += ((source, cst))
                jsImports ++= jsSpecs
                goImports ++= jsSpecs.filter(_.startsWith("go:"))
                queue.enqueueAll(packageImports)
                Runner.pure(())
            }
          }
        }

        def loop(): F[Unit] = {
          if queue.isEmpty then Runner.pure(())
          else {
            val pkg = queue.dequeue()
            if seenPackages.contains(pkg) then loop()
            else {
              seenPackages += pkg
              resolvePackageFiles(pkg, moduleRoots).flatMap {
                case None =>
                  errors += s"Cannot resolve package import '$pkg'"
                  loop()
                case Some(files) =>
                  files.foldLeft(Runner.pure[F, Unit](())) { (accF, p) =>
                    accF.flatMap(_ => addFile(p))
                  }.flatMap(_ => loop())
              }
            }
          }
        }

        addFile(mainPath).flatMap { _ =>
          loop().map { _ =>
            if errors.nonEmpty then Left(errors.toVector)
            else {
              val mainSource = loaded.headOption.map(_._1).getOrElse(Source(FileNameAndContent("<module>", "")))
              val csts = loaded.map(_._2).toVector
              Right(ModuleLoadResult(csts, mainIndex = 0, mainSource, jsImports.toSet, goImports.toSet))
            }
          }
        }
    }
  }

  private def analyze(
      source: Source,
      jsImports: Map[String, JSImportSignature] = Map.empty,
      goImports: Map[String, GoImportSignature] = Map.empty
  ): Either[Seq[String], (AST, Option[AST])] = {
    given parseReporter: VectorReporter[ParseError] = new VectorReporter[ParseError]()
    given elabReporter: VectorReporter[ElabProblem] = new VectorReporter[ElabProblem]()

    val parsed = for {
      chars <- CharReader.read(source)
      tokens <- Tokenizer.tokenize(chars)
    } yield Parser.parseFile(tokens)

    val parseProblems = parseReporter.getReports
    if (parseProblems.nonEmpty) {
      Left(renderProblems(parseProblems, source))
    } else {
      parsed match {
        case Left(err) =>
          Left(renderProblems(Seq(err), source))
        case Right(cst) =>
          val module = ProceduralSolverModule
          val solver = module.makeSolver[ElabConstraint](new ElabHandlerConf(module))
          val resultCell = module.newOnceCell[ElabConstraint, AST](solver)
          val tyCell = module.newOnceCell[ElabConstraint, AST](solver)
          // Merge Go imports into jsImports for now (both use similar Param-based signatures)
          val allImports = jsImports ++ goImports.map { case (k, v) => (k, JSImportSignature(v.fields)) }
          val ctx = ElabContext(bindings = Map.empty, types = Map.empty, jsImports = allImports, reporter = elabReporter)

          module.addConstraint(solver, ElabConstraint.InferTopLevel(cst, resultCell, tyCell, ctx))
          module.run(solver)

          val elabProblems = elabReporter.getReports
          if (elabProblems.nonEmpty) {
            Left(renderProblems(elabProblems, source))
          } else {
            val maybeAst = module.readStable(solver, resultCell).map(ast => substituteSolutions(ast)(using module, solver))
            val maybeTy = module.readStable(solver, tyCell).map(t => substituteSolutions(t)(using module, solver))
            maybeAst match {
              case Some(ast) => Right((ast, maybeTy))
              case None      => Left(Seq("Elaboration did not produce a result"))
            }
          }
      }
    }
  }

  private def analyzeModule(
      load: ModuleLoadResult,
      jsImports: Map[String, JSImportSignature],
      goImports: Map[String, GoImportSignature]
  ): Either[Seq[String], (AST, Option[AST])] = {
    given elabReporter: VectorReporter[ElabProblem] = new VectorReporter[ElabProblem]()

    val module = ProceduralSolverModule
    val solver = module.makeSolver[ElabConstraint](new ElabHandlerConf(module))
    val allImports = jsImports ++ goImports.map { case (k, v) => (k, JSImportSignature(v.fields)) }
    val baseCtx = ElabContext(bindings = Map.empty, types = Map.empty, jsImports = allImports, reporter = elabReporter)
    val preCtx = Elaborator.preRegisterDefs(load.csts, baseCtx)(using module, solver)

    val resultCells = load.csts.map { cst =>
      val resultCell = module.newOnceCell[ElabConstraint, AST](solver)
      val typeCell = module.newOnceCell[ElabConstraint, AST](solver)
      module.addConstraint(solver, ElabConstraint.InferTopLevel(cst, resultCell, typeCell, preCtx))
      (resultCell, typeCell)
    }

    module.run(solver)

    val elabProblems = elabReporter.getReports
    if elabProblems.nonEmpty then Left(renderProblems(elabProblems, load.mainSource))
    else {
      val asts = resultCells.map { (resCell, _) =>
        module.readStable(solver, resCell).map(ast => substituteSolutions(ast)(using module, solver))
      }
      val tys = resultCells.map { (_, tyCell) =>
        module.readStable(solver, tyCell).map(tpe => substituteSolutions(tpe)(using module, solver))
      }

      if asts.exists(_.isEmpty) then Left(Seq("Elaboration did not produce a result for one or more module files"))
      else {
        val merged = mergeModuleAsts(asts.flatten.toVector, load.mainIndex)
        val mainTy = tys.lift(load.mainIndex).flatten
        Right((merged, mainTy))
      }
    }
  }

  private def mergeModuleAsts(asts: Vector[AST], mainIndex: Int): AST = {
    val stmts = mutable.ArrayBuffer.empty[StmtAST]
    var tail: AST = AST.Tuple(Vector.empty, None)
    var span: Option[Span] = None

    asts.zipWithIndex.foreach { case (ast, idx) =>
      span = span.orElse(ast.span)
      ast match
        case AST.Block(elements, blockTail, _) =>
          stmts ++= elements
          if idx == mainIndex then tail = blockTail
        case other =>
          if idx == mainIndex then tail = other
          else stmts += StmtAST.ExprStmt(other, other.span)
    }

    AST.Block(stmts.toVector, tail, span)
  }

  private def resolveJSImportSignaturesFromSpecifiers(
      specifiers: Set[String]
  ): F[Map[String, JSImportSignature]] = {
    specifiers.foldLeft(Runner.pure[F, Map[String, JSImportSignature]](Map.empty)) { (accF, spec) =>
      accF.flatMap { acc =>
        resolveJSImportSignature(spec).map {
          case Some(sig) => acc + (JSImportSupport.normalizeModuleSpecifier(spec) -> sig)
          case None      => acc
        }
      }
    }
  }

  private def resolveGoImportSignaturesFromSpecifiers(
      specifiers: Set[String],
      preloadedSigs: Map[String, JSImportSignature]
  ): F[Map[String, GoImportSignature]] = {
    val names = specifiers.map(_.stripPrefix("go:"))
    val relevant =
      if names.nonEmpty then preloadedSigs.filter { case (key, _) => names.contains(key) }
      else preloadedSigs
    val goSigs = relevant.map { case (key, jsImportSig) =>
      key -> GoImportSignature(jsImportSig.fields, key)
    }
    Runner.pure(goSigs)
  }

  private def printLines(lines: Seq[String], toStderr: Boolean): F[Unit] =
    lines.foldLeft(Runner.pure[F, Unit](()))((acc, line) => acc.flatMap(_ => IO.println(line, toStderr)))

  private def formatAst(ast: AST, ty: Option[AST]): String = {
    val astDoc = ast.toDoc.toString
    ty match {
      case Some(tpe) =>
        val tyDoc = tpe.toDoc.toString
        s"Type: $tyDoc\nAST:\n$astDoc"
      case None =>
        s"AST:\n$astDoc"
    }
  }

  private def showAnalysis(result: Either[Seq[String], (AST, Option[AST])], output: Option[String]): F[Unit] = {
    result match {
      case Left(errors) =>
        printLines(errors, toStderr = true)
      case Right((ast, ty)) =>
        given coreReporter: VectorReporter[ElabProblem] = new VectorReporter[ElabProblem]()
        CoreTypeChecker.typeCheck(ast)
        val coreProblems = coreReporter.getReports
        val coreOk = coreProblems.isEmpty
        val coreCheckAction = {
          if coreOk then Runner.pure[F, Unit](())
          else {
            val rendered = renderProblems(coreProblems, source = Source(FileNameAndContent("<core>", "")))
            IO.println("Core type checker failed; skipping evaluation.", toStderr = true)
              .flatMap(_ => printLines(rendered, toStderr = true))
          }
        }

        coreCheckAction.flatMap { _ =>
          if !coreOk && output.isEmpty then Runner.pure[F, Unit](())
          else {
            output match
              case Some(pathStr) =>
                val rendered = formatAst(ast, ty)
                val path = io.pathOps.of(pathStr)
                IO.writeString(path, rendered, writeMode = WriteMode.Overwrite)
                  .flatMap(_ => IO.println(s"Wrote elaborated AST to '${io.pathOps.asString(path)}'."))
              case None =>
                val evalAst = ty match
                  case Some(tpe) =>
                    val (cpsAst, _) = EffectCPS.transformExpr(ast, tpe, EffectCPS.Config(transformIO = true))
                    cpsAst
                  case None => ast
                Evaluator.eval(evalAst).flatMap(value => IO.println(s"=> ${Evaluator.valueToString(value)}"))
          }
        }
    }
  }

  private def showType(expr: String, state: ReplState): F[Unit] = {
    val combined = state.combineInput(expr)
    val source = Source(FileNameAndContent("<stdin>", combined))
    resolveJSImportSignatures(source, combined).flatMap { jsImports =>
      analyze(source, jsImports = jsImports) match
        case Left(errors) =>
          printLines(errors, toStderr = true)
        case Right((ast, maybeTy)) =>
          given coreReporter: VectorReporter[ElabProblem] = new VectorReporter[ElabProblem]()
          CoreTypeChecker.typeCheck(ast)
          val coreProblems = coreReporter.getReports
          if coreProblems.nonEmpty then
            val rendered = renderProblems(coreProblems, source = Source(FileNameAndContent("<core>", "")))
            IO.println("Core type checker failed; skipping type display.", toStderr = true)
              .flatMap(_ => printLines(rendered, toStderr = true))
          else {
            maybeTy match
              case Some(tpe) =>
                IO.println(s"Type: ${tpe.toDoc.toString}")
              case None =>
                IO.println("No type information available.", toStderr = true)
          }
    }
  }

  private def runRepl(): F[Unit] = {
    Terminal.runTerminal(TerminalInit.Default) {
      def loop(state: ReplState)(using term: InTerminal[F]): F[Unit] = {
        InTerminal.readline(ReplInfo).flatMap {
          case LineRead(line) =>
            val trimmed = line.trim
            trimmed match
              case ":quit" | ":q" =>
                IO.println("Goodbye.")
              case TypeCommand(_, expr) =>
                val exprStr = Option(expr).map(_.trim).getOrElse("")
                val action = {
                  if exprStr.isEmpty then IO.println("Usage: :t <expression>", toStderr = true)
                  else showType(exprStr, state)
                }
                action.flatMap(_ => loop(state))
              case LoadCommand(_, pathStr) =>
                val fileStr = Option(pathStr).map(_.trim).getOrElse("")
                val action: F[ReplState] = {
                  if fileStr.isEmpty then IO.println("Usage: :l <file>", toStderr = true).map(_ => state)
                  else {
                    val path = io.pathOps.of(fileStr)
                    IO.exists(path).flatMap { exists =>
                      if !exists then IO.println(s"Input file '$fileStr' does not exist.", toStderr = true).map(_ => state)
                      else {
                        IO.readString(path).flatMap { content =>
                          val source = Source(FileNameAndContent(fileStr, content))
                          resolveJSImportSignatures(source, content).flatMap { jsImports =>
                            analyze(source, jsImports = jsImports) match
                              case Left(errors) =>
                                printLines(errors, toStderr = true).map(_ => state)
                              case Right((ast, _)) =>
                                given coreReporter: VectorReporter[ElabProblem] = new VectorReporter[ElabProblem]()
                                CoreTypeChecker.typeCheck(ast)
                                val coreProblems = coreReporter.getReports
                                if coreProblems.nonEmpty then
                                  val rendered = renderProblems(coreProblems, source = Source(FileNameAndContent("<core>", "")))
                                  IO.println("Core type checker failed; not loading file.", toStderr = true)
                                    .flatMap(_ => printLines(rendered, toStderr = true))
                                    .map(_ => state)
                                else IO.println(s"Loaded $fileStr.").map(_ => state.withLoaded(content))
                          }
                        }
                      }
                    }
                  }
                }
                action.flatMap(loop)
              case _ =>
                val combined = state.combineInput(line)
                val src = Source(FileNameAndContent("<stdin>", combined))
                resolveJSImportSignatures(src, combined)
                  .flatMap(jsImports => showAnalysis(analyze(src, jsImports = jsImports), None))
                  .flatMap(_ => loop(state))
          case StatusError(message) =>
            IO.println(s"Input error: $message", toStderr = true).flatMap(_ => loop(state))
          case UserInterrupted =>
            IO.println("Interrupted.")
          case EndOfFile =>
            IO.println("Goodbye.")
        }
      }

      loop(EmptyState)
    }
  }

  private def runFile(pathStr: String, module: ModuleOptions): F[Unit] = {
    val path = io.pathOps.of(pathStr)
    for {
      exists <- IO.exists(path)
      _ <-
        if !exists then IO.println(s"Input file '$pathStr' does not exist.", toStderr = true)
        else {
          loadModuleSources(path, module).flatMap {
            case Left(errors) =>
              printLines(errors, toStderr = true)
            case Right(load) =>
              resolveJSImportSignaturesFromSpecifiers(load.jsImportSpecifiers).flatMap { jsImports =>
                showAnalysis(analyzeModule(load, jsImports, Map.empty), None)
              }
          }
        }
    } yield ()
  }

  private def compileFile(input: String, output: Option[String], module: ModuleOptions): F[Unit] = {
    val path = io.pathOps.of(input)
    for {
      exists <- IO.exists(path)
      _ <-
        if !exists then IO.println(s"Input file '$input' does not exist.", toStderr = true)
        else {
          loadModuleSources(path, module).flatMap {
            case Left(errors) =>
              printLines(errors, toStderr = true)
            case Right(load) =>
              resolveJSImportSignaturesFromSpecifiers(load.jsImportSpecifiers).flatMap { jsImports =>
                showAnalysis(analyzeModule(load, jsImports, Map.empty), output)
              }
          }
        }
    } yield ()
  }

  private def formatFile(input: String): F[Unit] = {
    val path = io.pathOps.of(input)
    for {
      exists <- IO.exists(path)
      _ <-
        if !exists then IO.println(s"Input file '$input' does not exist.", toStderr = true)
        else {
          IO.readString(path).flatMap { content =>
            given parseReporter: VectorReporter[ParseError] = new VectorReporter[ParseError]()
            val source = Source(FileNameAndContent(input, content))
            val parsed = for {
              chars <- CharReader.read(source)
              tokens <- Tokenizer.tokenize(chars)
            } yield Parser.parseFile(tokens, preserveComments = true)

            val parseProblems = parseReporter.getReports
            if parseProblems.nonEmpty then printLines(renderProblems(parseProblems, source), toStderr = true)
            else {
              parsed match
                case Left(err) =>
                  printLines(renderProblems(Seq(err), source), toStderr = true)
                case Right(cst) =>
                  val rendered = cst.toDoc.toString
                  IO.writeString(path, rendered, writeMode = WriteMode.Overwrite)
                    .flatMap(_ => IO.println(s"Wrote formatted code to '${io.pathOps.asString(path)}'."))
            }
          }
        }
    } yield ()
  }

  private def ensureDir(pathStr: String): F[io.Path] = {
    val p = io.pathOps.of(pathStr)
    for {
      isDir <- IO.isDirectory(p)
      _ <- if !isDir then IO.createDirRecursiveIfNotExists(p) else Runner.pure(())
    } yield p
  }

  private def targetTsPath(inputPath: io.Path, outDir: io.Path): io.Path = {
    val name = io.pathOps.baseName(inputPath)
    val tsName =
      if name.contains(".") then name.replaceAll("\\.[^.]+$", ".ts") else s"$name.ts"
    io.pathOps.join(outDir, tsName)
  }

  private def compileToTypeScript(input: String, output: Option[String], module: ModuleOptions): F[Unit] = {
    val inPath = io.pathOps.of(input)
    for {
      exists <- IO.exists(inPath)
      _ <-
        if !exists then IO.println(s"Input path '$input' does not exist.", toStderr = true)
        else {
          IO.isDirectory(inPath).flatMap { isDir =>
            val defaultOut = {
              if isDir then io.pathOps.join(inPath, "ts-out")
              else {
                val inStr = io.pathOps.asString(inPath)
                val idx = inStr.lastIndexOf('/')
                val tsName = if inStr.contains(".") then inStr.replaceAll("\\.[^.]+$", ".ts") else s"$inStr.ts"
                if idx >= 0 then io.pathOps.of(inStr.take(idx + 1) + tsName.split('/').last) else io.pathOps.of(tsName)
              }
            }
            val outBaseStr = output.getOrElse(io.pathOps.asString(defaultOut))
            ensureDir(outBaseStr).flatMap { outDir =>
              val inputsF: F[Seq[io.Path]] = {
                if isDir then IO.listFiles(inPath).map(_.filter(p => io.pathOps.baseName(p).endsWith(".chester")))
                else Runner.pure(Seq(inPath))
              }

              inputsF.flatMap { paths =>
                paths.foldLeft(Runner.pure[F, Unit](())) { (acc, p) =>
                  acc.flatMap { _ =>
                    loadModuleSources(p, module).flatMap {
                      case Left(errs) =>
                        printLines(errs, toStderr = true)
                      case Right(load) =>
                        resolveJSImportSignaturesFromSpecifiers(load.jsImportSpecifiers).flatMap { jsImports =>
                          analyzeModule(load, jsImports, Map.empty) match
                            case Left(errs) =>
                              printLines(errs, toStderr = true)
                            case Right((ast, _)) =>
                              val tsProg = TypeScriptBackend.lowerProgram(ast)
                              val rendered = tsProg.toDoc.toString
                              val outPath = targetTsPath(p, outDir)
                              IO.writeString(outPath, rendered, writeMode = WriteMode.Overwrite)
                                .flatMap(_ => IO.println(s"Wrote TypeScript to '${io.pathOps.asString(outPath)}'."))
                        }
                    }
                  }
                }
              }
            }
          }
        }
    } yield ()
  }

  private def resolveJSImportSignatures(source: Source, content: String): F[Map[String, JSImportSignature]] = {
    val specifiers = extractJSImportSpecifiers(source).getOrElse(Set.empty)
    specifiers.foldLeft(Runner.pure[F, Map[String, JSImportSignature]](Map.empty)) { (accF, spec) =>
      accF.flatMap { acc =>
        resolveJSImportSignature(spec).map {
          case Some(sig) => acc + (JSImportSupport.normalizeModuleSpecifier(spec) -> sig)
          case None      => acc
        }
      }
    }
  }

  private def extractJSImportSpecifiers(source: Source): Option[Set[String]] = {
    given parseReporter: VectorReporter[ParseError] = new VectorReporter[ParseError]()
    val parsed = for
      chars <- CharReader.read(source)
      tokens <- Tokenizer.tokenize(chars)
    yield Parser.parseFile(tokens)
    parsed.toOption.map { cst =>
      def walk(node: chester.core.CST): Vector[String] = node match
        case chester.core.CST.Block(elements, tail, _) =>
          elements.flatMap(walk) ++ tail.toVector.flatMap(walk)
        case chester.core.CST.SeqOf(elements, _) =>
          val elems = elements.toVector
          val here = {
            if elems.headOption.exists { case chester.core.CST.Symbol("import", _) => true; case _ => false }
            then elems.collectFirst { case chester.core.CST.StringLiteral(mod, _) => mod }.toVector
            else Vector.empty
          }
          here ++ elems.flatMap(walk)
        case chester.core.CST.Tuple(elements, _) =>
          elements.flatMap(walk)
        case chester.core.CST.ListLiteral(elements, _) =>
          elements.flatMap(walk)
        case _ => Vector.empty
      walk(cst).toSet
    }
  }

  private def resolveJSImportSignature(moduleSpec: String): F[Option[JSImportSignature]] = {
    resolveDtsForModule(moduleSpec, allowTypesFallback = true).map { maybeDts =>
      maybeDts.map { dts =>
        val dtsSource = Source(FileNameAndContent(s"$moduleSpec.d.ts", dts))
        val tsAst = TypeScriptDeclParser.parse(dts, dtsSource)
        TypeScriptToChester.moduleSignature(tsAst, moduleSpec)
      }
    }
  }

  private def resolveDtsForModule(moduleSpec: String, allowTypesFallback: Boolean): F[Option[String]] = {
    val normalized = JSImportSupport.normalizeModuleSpecifier(moduleSpec)
    resolveNodeBuiltinDts(normalized).flatMap {
      case some @ Some(_) => Runner.pure(some)
      case None           => resolveNpmPackageDts(normalized, allowTypesFallback)
    }
  }

  private def resolveNodeBuiltinDts(normalizedModule: String): F[Option[String]] = {
    val parts = normalizedModule.split('/').toVector.filter(_.nonEmpty)
    val (dirParts, fileName) =
      if parts.isEmpty then (Vector.empty[String], "index.d.ts") else (parts.dropRight(1), parts.last + ".d.ts")
    val subpath = if parts.isEmpty then "" else parts.mkString("/")
    findTypesNodeBase().flatMap {
      case None => Runner.pure(None)
      case Some(base) =>
        val dir = dirParts.foldLeft(base)((p, seg) => io.pathOps.join(p, seg))
        val fullPath = io.pathOps.join(dir, fileName)
        IO.exists(fullPath).flatMap(ok => if ok then IO.readString(fullPath).map(Some(_)) else Runner.pure(None))
    }.flatMap {
      case some @ Some(_) => Runner.pure(some)
      case None           => fetchAndReadPackageTypes("@types/node", subpath)
    }
  }

  private def findTypesNodeBase(): F[Option[io.Path]] = {
    for
      wd <- IO.workingDir
      direct = io.pathOps.join(io.pathOps.join(io.pathOps.join(wd, "node_modules"), "@types"), "node")
      directOk <- IO.exists(direct)
      result <-
        if directOk then Runner.pure(Some(direct))
        else {
          val pnpmDir = io.pathOps.join(io.pathOps.join(wd, "node_modules"), ".pnpm")
          IO.exists(pnpmDir).flatMap { ok =>
            if !ok then Runner.pure(None)
            else {
              IO.listFiles(pnpmDir).flatMap { entries =>
                val candidates = entries.filter(p => io.pathOps.baseName(p).startsWith("@types+node@"))
                def firstOk(xs: Seq[io.Path]): F[Option[io.Path]] = {
                  xs.headOption match
                    case None => Runner.pure(None)
                    case Some(p) =>
                      val base = io.pathOps.join(io.pathOps.join(io.pathOps.join(p, "node_modules"), "@types"), "node")
                      IO.exists(base).flatMap(ex => if ex then Runner.pure(Some(base)) else firstOk(xs.tail))
                }
                firstOk(candidates)
              }
            }
          }
        }
    yield result
  }

  private def resolveNpmPackageDts(normalizedModule: String, allowTypesFallback: Boolean): F[Option[String]] = {
    val (pkgName, subpath) = splitNpmPackage(normalizedModule)
    fetchAndReadPackageTypes(pkgName, subpath).flatMap {
      case some @ Some(_) => Runner.pure(some)
      case None =>
        if !allowTypesFallback || pkgName.startsWith("@types/") then Runner.pure(None)
        else fetchAndReadPackageTypes(toDefinitelyTypedPackage(pkgName), subpath)
    }
  }

  private def fetchAndReadPackageTypes(pkgName: String, subpath: String): F[Option[String]] = {
    val encoded = encodeNpmRegistryPath(pkgName)
    val safeDir = pkgName.replace('/', '+').replace('@', '_')
    for
      wd <- IO.workingDir
      cacheRoot = io.pathOps.join(io.pathOps.join(wd, "js-typings"), "npm-cache")
      _ <- IO.createDirRecursiveIfNotExists(cacheRoot)
      pkgCache = io.pathOps.join(cacheRoot, safeDir)
      _ <- IO.createDirRecursiveIfNotExists(pkgCache)
      metaPath = io.pathOps.join(pkgCache, "metadata.json")
      _ <- IO.downloadToFile(s"https://registry.npmjs.org/$encoded", metaPath)
      metaStr <- IO.readString(metaPath)
      meta = ujson.read(metaStr)
      version = meta("dist-tags")("latest").str
      tarballUrl = meta("versions")(version)("dist")("tarball").str
      tgzPath = io.pathOps.join(pkgCache, s"$version.tgz")
      tgzExists <- IO.exists(tgzPath)
      _ <- if tgzExists then Runner.pure(()) else IO.downloadToFile(tarballUrl, tgzPath)
      extractDir = io.pathOps.join(pkgCache, s"pkg-$version")
      _ <- IO.createDirRecursiveIfNotExists(extractDir)
      packageDir = io.pathOps.join(extractDir, "package")
      packageOk <- IO.exists(packageDir)
      _ <-
        if packageOk then Runner.pure(())
        else IO.call(Seq("tar", "-xzf", io.pathOps.asString(tgzPath), "-C", io.pathOps.asString(extractDir))).map(_ => ())
      packageJsonPath = io.pathOps.join(packageDir, "package.json")
      pkgJsonOk <- IO.exists(packageJsonPath)
      result <-
        if !pkgJsonOk then Runner.pure(None)
        else {
          IO.readString(packageJsonPath).flatMap { pkgJsonStr =>
            val pkgJson = ujson.read(pkgJsonStr)
            val typesField = pkgJson.obj.get("types").orElse(pkgJson.obj.get("typings")).flatMap(_.strOpt)
            val cleaned = typesField.map(_.stripPrefix("./"))
            val baseCandidates = cleaned.toVector ++ Vector("index.d.ts")
            val candidates =
              if subpath.isEmpty then baseCandidates else baseCandidates ++ Vector(subpath + ".d.ts", subpath + "/index.d.ts")

            def firstExisting(paths: Vector[String]): F[Option[String]] = {
              paths.headOption match
                case None => Runner.pure(None)
                case Some(rel) =>
                  val full = rel.split('/').foldLeft(packageDir)((p, seg) => io.pathOps.join(p, seg))
                  IO.exists(full).flatMap(ex => if ex then IO.readString(full).map(Some(_)) else firstExisting(paths.tail))
            }

            firstExisting(candidates)
          }
        }
    yield result
  }

  private def splitNpmPackage(moduleSpec: String): (String, String) = {
    val parts = moduleSpec.split('/').toVector.filter(_.nonEmpty)
    if moduleSpec.startsWith("@") && parts.length >= 2 then
      val pkg = parts.take(2).mkString("/")
      val rest = parts.drop(2).mkString("/")
      (pkg, rest)
    else {
      val pkg = parts.headOption.getOrElse(moduleSpec)
      val rest = parts.drop(1).mkString("/")
      (pkg, rest)
    }
  }

  private def toDefinitelyTypedPackage(pkgName: String): String = {
    if pkgName.startsWith("@") then
      val parts = pkgName.split('/').toVector.filter(_.nonEmpty)
      if parts.length >= 2 then s"@types/${parts(0).stripPrefix("@")}__${parts(1)}" else s"@types/${pkgName.stripPrefix("@")}"
    else s"@types/$pkgName"
  }

  private def encodeNpmRegistryPath(pkgName: String): String =
    if pkgName.startsWith("@") then pkgName.replace("/", "%2F") else pkgName

  // Go import support (stub for future implementation)
  // To enable: build tools/go-type-extractor and ensure Go toolchain is available
  private def resolveGoImportSignatures(
      source: Source,
      content: String,
      preloadedSigs: Map[String, JSImportSignature] = Map.empty
  ): F[Map[String, GoImportSignature]] = {
    // For now, convert preloaded JSImportSignatures to GoImportSignatures
    val goSigs = preloadedSigs.map { case (key, jsImportSig) =>
      key -> GoImportSignature(jsImportSig.fields, key)
    }
    Runner.pure(goSigs)
  }

  private def extractGoImportSpecifiers(source: Source): Option[Set[String]] =
    extractJSImportSpecifiers(source).map(_.filter(_.startsWith("go:")))

  private def targetGoPath(inputPath: io.Path, outDir: io.Path): io.Path = {
    val name = io.pathOps.baseName(inputPath)
    val goName =
      if name.contains(".") then name.replaceAll("\\.[^.]+$", ".go") else s"$name.go"
    // If outDir path ends with .go, use it directly (single file output)
    val outDirStr = io.pathOps.asString(outDir)
    if outDirStr.endsWith(".go") then outDir
    else io.pathOps.join(outDir, goName)
  }

  private def loadGoSignaturesIfProvided(goSigsFile: Option[String]): F[Map[String, JSImportSignature]] = {
    goSigsFile match {
      case Some(path) =>
        val p = io.pathOps.of(path)
        IO.exists(p).flatMap { exists =>
          if exists then
            IO.readString(p).map { json =>
              try {
                // Parse JSON and convert to JSImportSignature map
                val parsed = ujson.read(json)
                val packages = parsed("packages").obj
                packages.map { case (pkgName, pkgData) =>
                  // Convert JSON package data to JSImportSignature
                  val functions = pkgData("functions").obj
                  val params = functions.map { case (funcName, funcData) =>
                    // For now, create stub function types since our JSON doesn't have full signatures yet
                    // Each function gets type: (...args: Any) -> String
                    val funcType = AST.Pi(
                      Vector(
                        chester.core.Telescope(
                          Vector(
                            chester.core.Param(
                              id = chester.uniqid.Uniqid.make[AST],
                              name = "args",
                              ty = AST.AnyType(None),
                              implicitness = chester.core.Implicitness.Explicit,
                              default = None
                            )
                          ),
                          chester.core.Implicitness.Explicit
                        )
                      ),
                      AST.StringType(None), // Assume returns String
                      Vector.empty, // No effects for now
                      None
                    )
                    chester.core.Param(
                      id = chester.uniqid.Uniqid.make[AST],
                      name = funcName,
                      ty = funcType,
                      implicitness = chester.core.Implicitness.Explicit,
                      default = None
                    )
                  }.toVector
                  pkgName -> JSImportSignature(params, chester.core.JSImportKind.Namespace)
                }.toMap
              } catch {
                case e: Exception =>
                  System.err.println(s"Warning: Failed to parse go-sigs file: ${e.getMessage}")
                  Map.empty[String, JSImportSignature]
              }
            }
          else IO.println(s"Warning: Go signatures file not found: $path", toStderr = true).map(_ => Map.empty)
        }
      case None => Runner.pure(Map.empty)
    }
  }

  private def extractGoTypes(packages: Vector[String], output: Option[String]): F[Unit] = {
    IO.println(s"Extracting Go package types for: ${packages.mkString(", ")}").flatMap { _ =>
      try {
        val signatures = GoTypeExtractor.extractPackages(packages)
        val outPath = output.map(io.pathOps.of).getOrElse(io.pathOps.of("go-signatures.json"))
        val outPathStr = io.pathOps.asString(outPath)
        GoTypeExtractor.saveToJson(signatures, outPathStr)
        IO.println(s"Wrote Go signatures to '${outPathStr}'.")
      } catch {
        case e: Exception =>
          IO.println(s"Error extracting Go types: ${e.getMessage}", toStderr = true)
      }
    }
  }

  private def compileToGo(
      input: String,
      output: Option[String],
      goSigsFile: Option[String],
      module: ModuleOptions
  ): F[Unit] = {
    val inPath = io.pathOps.of(input)
    for {
      exists <- IO.exists(inPath)
      _ <-
        if !exists then IO.println(s"Input path '$input' does not exist.", toStderr = true)
        else {
          IO.isDirectory(inPath).flatMap { isDir =>
            if isDir then {
              // Directory: compile all .chester files to go-out/
              val defaultOut = io.pathOps.join(inPath, "go-out")
              val outBaseStr = output.getOrElse(io.pathOps.asString(defaultOut))
              ensureDir(outBaseStr).flatMap { outDir =>
                IO.listFiles(inPath)
                  .map(_.filter(p => io.pathOps.baseName(p).endsWith(".chester")))
                  .flatMap { paths =>
                    paths.foldLeft(Runner.pure[F, Unit](())) { (acc, p) =>
                      acc.flatMap { _ =>
                        loadModuleSources(p, module).flatMap {
                          case Left(errors) =>
                            printLines(errors, toStderr = true)
                          case Right(load) =>
                            loadGoSignaturesIfProvided(goSigsFile).flatMap { preloadedSigs =>
                              resolveGoImportSignaturesFromSpecifiers(load.goImportSpecifiers, preloadedSigs).flatMap { goImports =>
                                val jsSpecs = load.jsImportSpecifiers -- load.goImportSpecifiers
                                resolveJSImportSignaturesFromSpecifiers(jsSpecs).flatMap { jsImports =>
                                  analyzeModule(load, jsImports, goImports) match
                                    case Left(errors) =>
                                      printLines(errors, toStderr = true)
                                    case Right((ast, _)) =>
                                      val goProg = GoBackend.lowerProgram(ast)
                                      val rendered = goProg.toDoc.toString
                                      val outPath = targetGoPath(p, outDir)
                                      IO.writeString(outPath, rendered, writeMode = WriteMode.Overwrite)
                                        .flatMap(_ => IO.println(s"Wrote Go code to '${io.pathOps.asString(outPath)}'."))
                                }
                              }
                            }
                        }
                      }
                    }
                  }
              }
            } else {
              // Single file: compile to specified output or input.go
              val inStr = io.pathOps.asString(inPath)
              val defaultOut = if inStr.contains(".") then inStr.replaceAll("\\.[^.]+$", ".go") else s"$inStr.go"
              val outFileStr = output.getOrElse(defaultOut)
              val outPath = io.pathOps.of(outFileStr)

              loadModuleSources(inPath, module).flatMap {
                case Left(errors) =>
                  printLines(errors, toStderr = true)
                case Right(load) =>
                  loadGoSignaturesIfProvided(goSigsFile).flatMap { preloadedSigs =>
                    resolveGoImportSignaturesFromSpecifiers(load.goImportSpecifiers, preloadedSigs).flatMap { goImports =>
                      val jsSpecs = load.jsImportSpecifiers -- load.goImportSpecifiers
                      resolveJSImportSignaturesFromSpecifiers(jsSpecs).flatMap { jsImports =>
                        analyzeModule(load, jsImports, goImports) match
                          case Left(errors) =>
                            printLines(errors, toStderr = true)
                          case Right((ast, _)) =>
                            val goProg = GoBackend.lowerProgram(ast)
                            val rendered = goProg.toDoc.toString
                            IO.writeString(outPath, rendered, writeMode = WriteMode.Overwrite)
                              .flatMap(_ => IO.println(s"Wrote Go code to '${io.pathOps.asString(outPath)}'."))
                      }
                    }
                  }
              }
            }
          }
        }
    } yield ()
  }

  def run(config: Config): F[Unit] = config match {
    case Config.Version =>
      IO.println(s"Chester version: ${VersionInfo.current}")
    case Config.Help =>
      IO.println(Main.usage)
    case Config.Run(None, _) =>
      runRepl()
    case Config.Run(Some(path), module) =>
      runFile(path, module)
    case Config.Compile(input, output, module) =>
      compileFile(input, output, module)
    case Config.CompileTS(input, output, module) =>
      compileToTypeScript(input, output, module)
    case Config.CompileGo(input, output, goSigs, module) =>
      compileToGo(input, output, goSigs, module)
    case Config.ExtractGoTypes(packages, output) =>
      extractGoTypes(packages, output)
    case Config.Format(input) =>
      formatFile(input)
  }
}

object CLI {
  def run[F[_]](config: Config)(using
      runner: Runner[F],
      terminal: Terminal[F],
      io: IO[F],
      spawn: Spawn[F]
  ): Unit = {
    Spawn.spawn {
      (new CLI[F]).run(config)
    }
  }
}
