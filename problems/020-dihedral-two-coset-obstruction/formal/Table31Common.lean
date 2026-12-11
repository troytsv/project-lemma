import Blocks020
namespace OneOverlap020.Table31
open Words Certificate Radix
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def suffixWeights (k : Nat) : List Nat := (List.range' (k+1) (15-k)).map (pairWeight 31)

def B (cap k rem seed : Nat) := Block 31 26 37 cap (suffixWeights k) rem seed
end OneOverlap020.Table31
