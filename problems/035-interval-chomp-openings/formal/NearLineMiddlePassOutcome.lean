import NearLineMiddlePassTable
namespace NearPass.Table
open Interval NearRim Band
noncomputable section
variable {a c x y i j t : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Name

def side (n : Name) (w : EndBits) : Prop :=
  n≠n1 ∧ n≠n49 ∧ w.l=false

instance sideDec (n : Name) (w : EndBits) : Decidable (side n w) := by
  unfold side; infer_instance

def EndBits.dropJ (w : EndBits) : EndBits := ⟨w.l,w.h,false,false⟩
def EndBits.dropK (w : EndBits) : EndBits := ⟨w.l,w.h,w.u,false⟩

def cross (n : Name) (w : EndBits) : Bool :=
  match n with
  | n53 => rule n49 w.dropK || rule n21 w.dropJ
  | _ => false

def more (n : Name) (w : EndBits) (e : Bool) : Prop :=
  (e → ¬rule n { w with l := !w.l }) ∧
  (w.h → ¬rule n { w with h := false }) ∧
  (w.u → ¬rule n { w with u := false }) ∧
  (w.v → ¬rule n { w with v := false })

instance moreDec (n : Name) (w : EndBits) (e : Bool) : Decidable (more n w e) := by
  unfold more; infer_instance

theorem evaluate (n : Name) (w : EndBits) (e : Bool) (valid : fits n w)
    (p : w.l → e) (q : e → n≠n1) :
    rule n w ↔ ¬side n w ∧ ¬cross n w ∧ more n w e := by
  obtain ⟨l,h,u,v⟩ := w
  cases n <;> revert valid p q <;> revert l h u v e <;> decide +kernel

#print axioms evaluate

end
end NearPass.Table
