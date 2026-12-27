import CFanFlagData
import CFanFlag
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

def seedOK :=
  bothB fun w=>bothB fun e=>bothB fun r=>bothB fun u=>bothB fun d=>
  bothB fun s=>bothB fun v=>bothB fun m=>bothB fun t=>
    let z := (newState w e r u d s v m t).id flags0
    z == fstSeq w e r u d s v m t 2 && z != 65535

set_option maxHeartbeats 0 in
theorem seed (w e r u d s v m t : Bool) :
    Tagged flags0 (newState w e r u d s v m t) (fstSeq w e r u d s v m t 2) := by
  have a : seedOK = true := by decide +kernel
  have h := bothUse (bothUse (bothUse (bothUse (bothUse (bothUse (bothUse (bothUse (bothUse
    a w) e) r) u) d) s) v) m) t
  simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  exact ⟨h.1,h.1 ▸ h.2⟩

def endOK (m t : Nat) :=
  allStates fun s=>s.id m==65535 || bothB fun o =>
    hop A73 o (hop t false (s.id m)) == (s.hit || (s.seenF && !o)).toNat

def EndLink (m t : Nat) := ∀ s z o, Tagged m s z →
  hop A73 o (hop t false z) = (s.hit || (s.seenF && !o)).toNat

theorem endLink {m t} (v : endOK m t = true) : EndLink m t := by
  rintro s _ o ⟨rfl,b⟩
  have h := stateUse v s
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  exact beq_iff_eq.mp (bothUse (h.resolve_left b) o)

theorem stop4 : EndLink flags4 A29 := endLink (by decide +kernel)
theorem stop6 : EndLink flags6 A40 := endLink (by decide +kernel)
theorem stop8 : EndLink flags8 A51 := endLink (by decide +kernel)
theorem stop10 : EndLink flags10 A62 := endLink (by decide +kernel)
#print axioms seed
#print axioms stop10

end
end Current.Fan
