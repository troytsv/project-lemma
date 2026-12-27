import TinyEightLowVSpec
namespace Interval.Eight.Rock.V
open Cube
noncomputable section
variable {a g t u n v i j k m x y z r e f b d p h l : Nat} {P Q : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 120000

def raw (t h u:Nat) := t%64+64*h+8192*u
def par (t:Nat) := (t/64+t/128+t/256+t/512+t/1024+t/2048)%2

def result (g t h u n v d:Nat) : Bool :=
  if v=0 then
    if n=0 then (endMask g d).testBit (raw t h u)
    else
      let i:=(127-t%128).log2
      (Rock.answer g i).testBit (Rock.addr i (raw t h u) n)
  else (answer g v.log2).testBit (addr t u n v)

def has (F: Nat → Bool) : Nat → Bool
  | 0 => false
  | k+1 => F k || has F k

def win (g t u n v:Nat) :=
  let d:=par t
  (early g).testBit (raw t 127 u) ||
  (result g t 127 u 0 0 (1-d) ||
  (has (fun j=>t.testBit j && result g (t-2^j) 127 (u%2^j)
    (n-n%2^j) (v%2^j-v%2^(j-7)) (if j<6 then d else 1-d)) 12 ||
  (has (fun j=>result g t (127-2^j) u (n%2^j) 0 d) 7 ||
  (has (fun j=>u.testBit j && result g t 127 (u-2^j) n (v%2^j) d) 6 ||
  (has (fun j=>n.testBit j && result g t 127 u (n-2^j) v d) 7 ||
  has (fun j=>v.testBit j && result g t 127 u n (v-2^j) d) 5)))))

def packT (r x:Nat) := (2^(r+1)-1)+2^(r+1)*x+(4096-2^(r+8))
def packV (r b:Nat) := 2^r+b%2^r
def packC (r b:Nat) := (2^(r+1)-1)+2^(r+1)*(b/2^r)
def valid (t u v:Nat) := t%128≠127 ∧ u<64 ∧ t%2^(u.log2+1)=2^(u.log2+1)-1 ∧ v%2^((4095-t).log2-7)=0
instance instVal (t u v:Nat) : Decidable (valid t u v) := by unfold valid;infer_instance

def check (g r x b:Nat) :=
  let t:=packT r x
  let v:=packV r b
  let c:=packC r b
  let u:=c%2^(4095-t).log2
  !decide (valid t u v) || ((answer g r).testBit (x+128*b) == !(win g t u (c-u) v))
def Audit (g r:Nat) := ∀ x:Fin 128, ∀ b:Fin 64, check g r x.val b.val = true
instance (g r:Nat) : Decidable (Audit g r) := by unfold Audit;infer_instance
theorem three0 : Audit 3 0 := by decide +kernel
theorem three1 : Audit 3 1 := by decide +kernel
theorem three2 : Audit 3 2 := by decide +kernel
theorem three3 : Audit 3 3 := by decide +kernel
theorem three4 : Audit 3 4 := by decide +kernel

end
end Interval.Eight.Rock.V

