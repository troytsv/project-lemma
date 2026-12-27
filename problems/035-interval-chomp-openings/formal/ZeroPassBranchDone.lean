import ZeroPassBranchEdge
import MiddleSwitchSolid
namespace Screen.DuoPass.FifthHigh.Shear
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

variable (s : Bounds a c k m) (h : Gaps a c k m j P)
include s h

theorem Gaps.solid (l:j<x) (u:x≤k+m-2) :
    ¬goodAt a c off P (3*a+x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.l;have :=h.u
  let y := if x=m then m-1 else if x<m-1 ∧ x%2=1 then k+x+1 else m
  have w : (j<x ∧ x≤k+m-2 ∧ x≠m ∧ y=m ∧ (x<m → x%2=0 ∨ x=m-1)) ∨
      (x=m ∧ y=m-1) ∨ (j<x ∧ x<m-1 ∧ x%2=1 ∧ y=k+x+1) := by
    unfold y;repeat' first | split | omega
  let R:=duo a c P (3*a+x) (3*a+y)
  apply Answer.reject (y:=3*a+y)
  refine ⟨(h.q x (by omega)).mpr (by omega),⟨(h.q y (by omega)).mpr (by omega),
    by unfold D;omega⟩,Screen.Coast.shearSolid (P:=R) s h.l h.u
      (ZeroRead.holdDuo s h.f (by omega) (by omega)) ?_ ?_ w ?_⟩
  · intro z p
    by_cases v : z≤4*a
    · omega
    have :=h.cap z p.1.1 (by omega);have b:=p.2;have d:=p.1.2;unfold D at d b;omega
  · intro t u;unfold R;rw [duo_eq,h.q t u];unfold Gone D;omega
  rw [popEq (Q:=P) (by intro z l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
  exact h.left

theorem Gaps.loss (d: Odd a c k m) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.l;have :=h.u
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind v ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,z⟩
    by_cases u : x≤3*a
    · exact Narrow.allLow s h.f ((h.q 0 (by omega)).mpr (by omega))
        ((h.q 1 (by omega)).mpr (by omega)) ((h.q _ (by omega)).mpr (by omega))
        x u ⟨p,z⟩
    by_cases l : 4*a<x
    · obtain ⟨y,q,w⟩:=h.high s l p
      have :=h.cap _ p l
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      exact (Interval.recursion.mp z).2 ⟨_,q,ih _ (n ▸ dec) w rfl⟩
    by_cases b:x=4*a
    · subst x;exact (h.drop s).reject ⟨p,z⟩
    by_cases e:x=4*a-2
    · subst x;exact h.edge s d ⟨p,z⟩
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤x by omega)
    have r:=(h.q i (by omega)).mp p
    by_cases t : j<i
    · exact h.solid s t (by omega) ⟨p,z⟩
    by_cases i1:i=1
    · subst i;exact ((h.one s d (i:=2) (by omega) (by omega)).flip
        (by unfold D;omega)).reject ⟨p,z⟩
    exact (h.one s d (by omega) (by omega)).reject ⟨p,z⟩

#print axioms Gaps.loss
end
end Screen.DuoPass.FifthHigh.Shear
