import Lean.Elab.Term
namespace Current
open Lean
/-- Decode little-endian hex by a balanced tree to avoid quadratic parsing. -/
def fromHex (s : ByteArray) (i : Nat) : Nat → Nat
  | 0 => 0
  | 1 =>
    let v := s[i]!.toNat
    if v ≥ 97 then v-87 else v-48
  | n+2 =>
    let k := (n+2)/2
    let j := n+2-k
    (fromHex s i k <<< (4*j)) ||| fromHex s (i+k) j
termination_by n=>n
decreasing_by all_goals omega

elab "bulk" b:str : term => do
  let bytes := b.getString.toUTF8
  if bytes.data.any (fun v => !(48≤v && v≤57 || 97≤v && v≤102)) then
    throwError "invalid hexadecimal numeral"
  return mkRawNatLit (fromHex bytes 0 bytes.size)

example : bulk "fedcba12345" = 0xfedcba12345 := by rfl
end Current
