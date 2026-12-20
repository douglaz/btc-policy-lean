import Lake
open Lake DSL System

package «secp-shim»

private def shellPath (name : String) : IO FilePath := do
  let some path ← IO.getEnv name
    | throw (IO.userError s!"{name} is missing; enter the pinned development shell")
  return FilePath.mk path

target secpO pkg : FilePath := do
  let includeDir ← getLeanIncludeDir
  let headers ← shellPath "SECP256K1_INCLUDE"
  let src ← inputTextFile (pkg.dir / "secp.c")
  buildO (pkg.buildDir / "secp.o") src #[s!"-I{includeDir}"]
    #["-std=c11", "-fPIC", "-Wall", "-Wextra", "-Werror", s!"-I{headers}"]
    (extraDepTrace := getLeanTrace)

target secpLibrary : Dynlib := do
  let libDir ← shellPath "SECP256K1_LIB"
  let path ← inputBinFile (libDir / "libsecp256k1.so")
  return path.map fun path => {name := "secp256k1", path}

target nodeO pkg : FilePath := do
  let includeDir ← getLeanIncludeDir
  let headers ← shellPath "SECP256K1_INCLUDE"
  let tls ← shellPath "OPENSSL_INCLUDE"
  let src ← inputTextFile (pkg.dir / "node.c")
  buildO (pkg.buildDir / "node.o") src #[s!"-I{includeDir}"]
    #["-std=c11", "-fPIC", "-Wall", "-Wextra", "-Werror", s!"-I{headers}", s!"-I{tls}"]
    (extraDepTrace := getLeanTrace)

private def tlsLibrary (name : String) : FetchM (Job Dynlib) := do
  let libDir ← shellPath "OPENSSL_LIB"
  let path ← inputBinFile (libDir / s!"lib{name}.so")
  return path.map fun path => {name, path}

target sslLibrary : Dynlib := tlsLibrary "ssl"

target cryptoLibrary : Dynlib := tlsLibrary "crypto"
