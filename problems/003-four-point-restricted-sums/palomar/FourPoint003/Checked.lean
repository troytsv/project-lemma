module

public import FourPoint003.ReflectionData

@[expose] public section

namespace FourPointRestrictedSums.ReflectionProof

open FourPointRestrictedSums.LinearCertificate

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem certificate_valid : valid 5 negatives outputs [] certificate = true := by
  decide +kernel

end FourPointRestrictedSums.ReflectionProof
