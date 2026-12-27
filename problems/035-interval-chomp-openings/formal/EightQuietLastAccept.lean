import EightQuietLastSpec
namespace Interval.Eight.Last
noncomputable section
open Quiet Cube
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
variable {a m n i j b d h l t w x y z r K W g u v : Nat} {P Q:Board} {B:Data} {J:Mark}

instance (g u v:Nat) : Decidable (allowed g u v) := by unfold allowed;split <;> infer_instance
instance (g u v:Nat) : Decidable (strikeWin g u v) := by unfold strikeWin;infer_instance
def entry (B:Data) (g W K n M u v:Nat) : Prop :=
  let y:=8*u+7
  let z:=8*v+7
  let w:=(M >>> (14*(16*u+v)))%16384
  allowed g y z → if strikeWin g y z then find K n (init y z) w=true
    else response B W K n (init y z) w true=true
instance (B:Data) (g W K n M u v:Nat) : Decidable (entry B g W K n M u v) := by
  unfold entry;dsimp only;infer_instance
theorem found (v:find K n m w) : Known K n m := by
  simp only [find,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
  exact ⟨_,v⟩
theorem accept (M R:Nat)
    (p:∀ i:Fin 8,∀ j:Fin 16,entry B g W K n M i.val j.val)
    (q:Jet.every (fun i=>verified B W K n (key K i) (R>>>(280*i))) n) :
    Table B g W K n := by
  constructor
  · intro i l;have :=Jet.get q l;exact ⟨_,this⟩
  intro u v l h a
  have b:=a.1;split at b
  all_goals
    have r:=p ⟨u/8,by omega⟩ ⟨v/8,by omega⟩
    simp only [entry,show 8*(u/8)+7=u by omega,show 8*(v/8)+7=v by omega] at r
    have :=r a
    split at this
    · exact .inl ⟨by assumption,found this⟩
    exact .inr ⟨by assumption,_,this⟩
#print axioms accept
end
end Interval.Eight.Last

