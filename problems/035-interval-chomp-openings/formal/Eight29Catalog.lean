import Eight29Prior
import Silence
namespace Eight29
open Interval
set_option maxHeartbeats 250000

variable {U:Nat→Book} {x y z:Nat} {L:Sheet}

def Region (U:Nat→Book) (x y:Nat) :=
  (∀ i,i<x→Ready i (U i)) → ∀ i,i<y→Ready i (U i)

theorem region (f:free x) (a:header U x L=true) (b:Segment U x L 65536 3801088) :
    Region U x (x+1) := by
  intro h i l
  by_cases s:i=x
  · subst i
    exact Checked.ready ⟨a,b⟩ f h
  · exact h _ (by omega)

def missing (B:Book) : Bool :=
  B.root==0 &&
  allBelow (fun d=>if gap d then
    let T:=B.T d
    digit T 0==0 && digit T 1==0 && digit T 2==1 && digit T 3==1
  else true) 58

theorem absent (x:Nat) (f:¬free x) (a:missing (U x)=true) : Region U x (x+1) := by
  intro h i l
  by_cases s:i=x
  · subst i
    rw [missing,Bool.and_eq_true,beq_iff_eq] at a
    refine Ready.forbidden ?_ a.1 f
    intro d g
    have p:=below a.2 (i:=d) (by unfold gap at g; omega)
    simp only [g,↓reduceIte,Bool.and_eq_true,beq_iff_eq] at p
    exact ⟨p.1.1.1,p.1.1.2,p.1.2,p.2⟩
  · exact h _ (by omega)

theorem combine (a:Region U x y) (b:Region U y z) : Region U x z := fun h=>b (a h)

theorem silent (all:Region U 0 415) : Silent 29 8 Eight29.free 415 := by
  classical
  intro P a x l g
  let v:Word:=fun i=>decide (Eight29.free (x+i) → P (x+i))
  have fits:Fits x (cut 29 8 P x) v := by
    constructor
    · intro j y f k p
      exact ⟨a.2.2 y p.1 j f k,fun w=>p.2 (D.trans w k)⟩
    · intro y p
      refine ⟨a.1 _ p.1,?_⟩
      by_cases e:y<x
      · exact .inl e
      have r:=p.2
      refine .inr ⟨by unfold D at r; unfold gap;omega,?_⟩
      simp only [v,decide_eq_true_eq,show x+(y-x)=y by omega]
      exact fun _=>p.1
    · intro y f u no
      exfalso
      apply no
      rcases u with t|⟨b,bit⟩
      · exact ⟨a.2.1 y (by omega) f,by unfold D;omega⟩
      · unfold gap at b
        simp only [v,decide_eq_true_eq,show x+(y-x)=y by omega] at bit
        exact ⟨bit f,by unfold D;omega⟩
  have r:=all (fun _ h=>False.elim (by omega)) x l
  apply r.quiet v
  · intro i k b
    exact decide_eq_true (a.2.1 (x+i) (by omega))
  · exact (r.claim _ _ fits).2 ⟨a.1 _ g.1,g.2⟩

end Eight29
