package chester.cli

import scala.language.experimental.genericNumberLiterals

final case class ModuleOptions(
    root: Option[String] = None,
    paths: Vector[String] = Vector.empty
)

enum Config:
  case Run(file: Option[String], module: ModuleOptions = ModuleOptions())
  case Compile(input: String, output: Option[String], module: ModuleOptions = ModuleOptions())
  case CompileTS(input: String, output: Option[String], module: ModuleOptions = ModuleOptions())
  case CompileGo(input: String, output: Option[String], goSigs: Option[String], module: ModuleOptions = ModuleOptions())
  case ExtractGoTypes(packages: Vector[String], output: Option[String])
  case Format(input: String)
  case Version
  case Help
