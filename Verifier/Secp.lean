namespace Verifier.Secp

inductive Error where
  | badKeyLength
  | badKeyPrefix
  | keyNotOnCurve
  | signatureTooLong
  | notStrictDer
  | highS
  | badDigestLength
  | verifyFailed
  | invalidScalar
  | contextFailed
  | badTweakLength
  | serializationFailed
  | foreignFailure (status : UInt32)
  deriving BEq, Repr

instance : ToString Error where
  toString
    | .badKeyLength => "bad-key-length"
    | .badKeyPrefix => "bad-key-prefix"
    | .keyNotOnCurve => "key-not-on-curve"
    | .signatureTooLong => "signature-too-long"
    | .notStrictDer => "not-strict-der"
    | .highS => "high-s"
    | .badDigestLength => "bad-digest-length"
    | .verifyFailed => "verify-failed"
    | .invalidScalar => "invalid-scalar"
    | .contextFailed => "context-failed"
    | .badTweakLength => "bad-tweak-length"
    | .serializationFailed => "serialization-failed"
    | .foreignFailure status => s!"foreign-failure ({status})"

@[extern "verifier_secp_check_point"]
private opaque checkPointNative (key : @& ByteArray) : UInt32 := 255

@[extern "verifier_secp_check_signature"]
private opaque checkSignatureNative (signature : @& ByteArray) : UInt32 := 255

@[extern "verifier_secp_verify"]
private opaque verifyNative (key signature digest : @& ByteArray) : UInt32 := 255

@[extern "verifier_secp_tweak_add"]
private opaque tweakAddNative (key tweak : @& ByteArray) : Except UInt32 ByteArray := .error 255

private def result : UInt32 → Except Error Unit
  | 0 => .ok ()
  | 1 => .error .badKeyLength
  | 2 => .error .badKeyPrefix
  | 3 => .error .keyNotOnCurve
  | 4 => .error .signatureTooLong
  | 5 => .error .notStrictDer
  | 6 => .error .highS
  | 7 => .error .badDigestLength
  | 8 => .error .verifyFailed
  | 9 => .error .invalidScalar
  | 10 => .error .contextFailed
  | status => .error (.foreignFailure status)

/-- Check a 33-byte compressed secp256k1 point. -/
def checkPoint (key : ByteArray) : Except Error Unit :=
  result (checkPointNative key)

/-- Check the WIR-6 DER size, encoding and scalar constraints. -/
def checkSignature (signature : ByteArray) : Except Error Unit :=
  result (checkSignatureNative signature)

/-- Verify a WIR-6 signature with a compressed point and an already computed 32-byte digest. -/
def verify (key signature digest : ByteArray) : Except Error Unit :=
  result (verifyNative key signature digest)

inductive TweakError where
  | notDerivable
  | shim (error : Error)
  deriving BEq, Repr

instance : ToString TweakError where
  toString
    | .notDerivable => "not-derivable"
    | .shim error => toString error

/-- Add a 32-byte big-endian tweak times the generator to a compressed public point. -/
def tweakAdd (key tweak : ByteArray) : Except TweakError ByteArray :=
  match tweakAddNative key tweak with
  | .ok point => .ok point
  | .error 11 => .error (.shim .badTweakLength)
  | .error 12 => .error .notDerivable
  | .error 13 => .error (.shim .serializationFailed)
  | .error status =>
    match result status with
    | .error error => .error (.shim error)
    | .ok () => .error (.shim (.foreignFailure status))

end Verifier.Secp
