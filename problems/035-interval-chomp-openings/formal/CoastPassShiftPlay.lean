import CoastPassShift
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem Shift.peel (sz : Bounds a c k n) (v : Shift a n i j t P)
    (r : Nat) (l : 3≤r) (u : r≤t) (e : (r<i ∧ r%2=1) ∨ (i<r ∧ r%2=0)) :
    Shift a n i j (r-2) (duo a c P (3*a+r) (3*a+(r-1))) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  have :=v.l;have :=v.u;have :=v.o;have :=v.tl;have :=v.tu;have :=v.e
  have :=v.il;have :=v.ij;have :=v.ev
  refine ⟨v.il,v.ij,v.ev,v.l,v.u,v.o,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_⟩
  · intro z b
    exact ⟨⟨v.low z (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · exact ⟨⟨v.pinned,by unfold D;omega⟩,by unfold D;omega⟩
  · intro z b d w
    rw [duo_eq,duo_eq,v.paired z b d w]
    unfold Gone D
    exact and_congr_right fun _=>by omega
  · intro z b d
    rw [duo_eq,v.upper z b d]
    unfold Gone D;omega
  · intro z
    rw [duo_eq,v.top];unfold Gone D;omega
  have a':=toggle (a:=a) (by omega) (by omega) (v.low _ u) c
  have b':=toggle (a:=a) (by omega) (by omega)
    (show cut a c P (3*a+r) (3*a+(r-1)) from ⟨v.low _ (by omega),by unfold D;omega⟩) c
  unfold duo;have :=v.debt;omega

theorem Shift.loss (sz : Bounds a c k n) (guard : ∀ {P t}, Shift a n i j t P → Room a c (3*a) P → ¬goodAt a c off P (3*a+1))
    (v : Shift a n i j t P) (f : Room a c (3*a) P) :
    Loss a c off P := by
  induction t using Nat.strongRecOn generalizing P with
  | ind t ih =>
    have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
    have :=v.l;have :=v.u;have :=v.o;have :=v.tl;have :=v.tu;have :=v.e
    have :=v.il;have :=v.ij;have :=v.ev
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,h⟩
    by_cases l : x≤3*a
    · exact allLow sz f (v.low 0 (by omega)) (v.low 1 (by omega))
        ((v.upper _ (by omega) (by omega)).mpr (by omega)) x l ⟨p,h⟩
    by_cases u : 4*a<x
    · exact v.onX sz f x u ⟨p,h⟩
    obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    by_cases q : r=1
    · subst r
      exact guard v f ⟨p,h⟩
    have r' : r≤a := by omega
    by_cases w : (r≤i ∧ r%2=0) ∨ (i<r ∧ r%2=1) ∨ t<r
    · exact v.onQ sz f r (by omega) r' w ⟨p,h⟩
    apply (recursion.mp h).2
    refine ⟨3*a+(r-1),⟨v.low _ (by omega),by unfold D;omega⟩,?_⟩
    exact ih _ (by omega : r-2<t) (v.peel sz r (by omega) (by omega) (by omega))
      (CrestPass.kept sz.toSize f (by omega) (by omega))


#print axioms Shift.loss
end
end Screen.Coast.Narrow
