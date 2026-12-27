import ZeroPassHMeasure
namespace Screen.DuoPass.FifthHigh.ZeroRead.Spur
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem tipOnly (s : Bounds a c k m) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : P (3*a+1)) (p : P (4*a+1))
    (mid : ∀ j,m<j → j≤k → j≠i → P (3*a+j)) (e : hs a P%2=1)
    (cap : ∀ y,P y → 4*a≤y → y=4*a+1) (g : ¬Loss a c off (cut a c P (3*a+1))) :
    Loss a c off P := by
  have :=s.w;have :=s.l;have :=s.offset;have :=s.sum
  have move (x) (l : 3*a+1<x) (u : x<4*a) (q : P x) :
      Answer a c P x (4*a+1) := by
    let R:=duo a c P x (4*a+1)
    obtain ⟨j,v,w,d,b⟩ : ∃ j,m<j ∧ j≤k ∧ j≠i ∧ x≠3*a+j :=
      ⟨if i≠k ∧ x≠3*a+k then k else if i≠k-1 ∧ x≠3*a+(k-1) then k-1 else k-2,
        by repeat' first | omega | split⟩
    refine ⟨q,⟨p,by unfold D;omega⟩, Narrow.bareAny (P:=R) s (holdDuo s f (by omega) (by omega))
      ⟨⟨q0,by unfold D;omega⟩,by unfold D;omega⟩ ?_
      (.inl ⟨⟨q1,by unfold D;omega⟩,by unfold D;omega⟩) ?_
      ⟨j,v,w,⟨mid _ v w d,by unfold D;omega⟩,by unfold D;omega⟩⟩
    · intro y r;apply Nat.le_of_not_gt;intro d
      exact r.2 (.inl (cap _ r.1.1 (by omega)).symm)
    change hs a (cut a c (cut a c P x) (4*a+1))%2=0
    rw [extra (by omega)]
    unfold hs at e ⊢
    rw [←Narrow.toggle (by omega) (by omega) q c]
    omega
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨y,r,z⟩
  by_cases low : y≤3*a
  · by_cases v : i=k-1
    · exact Narrow.Shift.allLow s f q0 q1 (mid (k-2) (by omega) (by omega) (by omega)) _ low ⟨r,z⟩
    exact Narrow.allLow s f q0 q1 (mid (k-1) (by omega) (by omega) (by omega)) _ low ⟨r,z⟩
  by_cases t : y=3*a+1
  · subst y;exact g z
  by_cases high : y<4*a
  · exact (move y (by omega) high r).reject ⟨r,z⟩
  obtain ⟨j,v,w,d⟩ : ∃ j,m<j ∧ j≤k ∧ j≠i := ⟨if i=k then k-1 else k,by split <;> omega⟩
  rw [cap _ r (by omega)] at z r
  exact ((move (3*a+j) (by omega) (by omega) (mid _ v w d)).flip (by unfold D;omega)).reject ⟨r,z⟩

#print axioms tipOnly

end
end Screen.DuoPass.FifthHigh.ZeroRead.Spur
