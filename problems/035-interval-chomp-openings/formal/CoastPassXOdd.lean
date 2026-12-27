import CoastPassXOrd
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000


theorem Archway.peel (sz : Bounds a c k n) (v : Archway a n j t P)
    (r : Nat) (l : 4≤r) (u : r≤t) (e : r%2=0) :
    Archway a n j (r-2) (duo a c P (3*a+r) (3*a+(r-1))) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  have :=v.l;have :=v.u;have :=v.o;have :=v.tl;have :=v.tu;have :=v.e
  refine ⟨v.l,v.u,v.o,by omega,by omega,by omega,?_,?_,?_,?_⟩
  · intro z b
    exact ⟨⟨v.low z (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · intro z b d w
    rw [duo_eq,duo_eq,v.paired z b d w]
    unfold Gone D
    exact and_congr_right fun _=>by omega
  · intro z b d
    rw [duo_eq,v.upper z b d]
    unfold Gone D;omega
  intro z
  rw [duo_eq,v.top];unfold Gone D;omega

theorem Archway.loss (sz : Bounds a c k n) (guard : Screen.DuoPass.Y.Jump.EndGuard a c n)
    (v : Archway a n j t P) (f : Room a c (3*a) P) :
    Loss a c off P := by
  induction t using Nat.strongRecOn generalizing P with
  | ind t ih =>
    have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
    have :=v.l;have :=v.u;have :=v.o;have :=v.tl;have :=v.tu;have :=v.e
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
      exact guard f j t v.l v.u v.o v.e v.tl v.tu v.low v.paired v.upper v.top ⟨p,h⟩
    have r' : r<a := by
      by_cases w : r=a
      · rw [show 3*a+r=4*a+0 by omega,v.top] at p;omega
      omega
    by_cases w : r=2 ∨ r%2=1 ∨ t<r
    · exact v.onQ sz f r (by omega) r' w ⟨p,h⟩
    apply (recursion.mp h).2
    refine ⟨3*a+(r-1),⟨v.low _ (by omega),by unfold D;omega⟩,?_⟩
    exact ih _ (by omega : r-2<t) (v.peel sz r (by omega) (by omega) (by omega))
      (CrestPass.kept sz.toSize f (by omega) (by omega))

theorem xOdd (s : Bounds a c k n) (guard : Screen.DuoPass.Y.Jump.EndGuard a c n)
    (f : Room a c (3*a) P) (j t : Nat) (l : 3≤j) (u : j<n) (o : j%2=1)
    (e : t%2=0) (tl : 2≤t) (tu : t<j) (low : ∀ z, z≤t → P (3*a+z))
    (lowPair : ∀ z, 3≤z → z<j → z%2=1 → (P (3*a+z) ↔ P (3*a+z+1)))
    (upper : ∀ z, j≤z → z<a → (P (3*a+z) ↔ z≠j ∧ z≠n+1))
    (top : ∀ z, P (4*a+z) ↔ 1≤z ∧ z≤t ∧ z≠2) : Loss a c off P :=
  Archway.loss s guard ⟨l,u,o,e,tl,tu,low,lowPair,upper,top⟩ f

#print axioms xOdd
end
end Screen.Coast.Narrow
