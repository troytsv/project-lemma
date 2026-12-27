import NearLineEdgeHingeStock
namespace NearPass.Hinge.Parcel
open Interval NearRim Band Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1200000


theorem mate (s : Size a c) (l : x%2=0) (_v : x<e) (o : e%2=1) (_b : e≤c-3)
    (p : P (a+x)) (left : ∀ i, x≤i → i<e → i%2=1 → P (a+i) → P (a+(i+1)))
    (right : pairs P (a+(e+1)) (a+(c-2))) :
    EvenMate a c x P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  let R : Board := fun z=>x≤z ∧ z%2=0 ∧ P (a+z)
  have witness (i) (d : x<i) : ∃ y, x≤y ∧ y<i ∧ R y ∧ ∀ t, y<t → t<i → ¬R t :=
    Gap.popmax (fun g=>popVoid g (by omega) d ⟨by omega,l,p⟩)
  let f := fun i=> if h : x<i then Classical.choose (witness i h) else 0
  have ok (i) (d : x<i) : x≤f i ∧ f i<i ∧ R (f i) ∧ ∀ t, f i<t → t<i → ¬R t := by
    unfold f; rw [dite_eq_left d];exact Classical.choose_spec (witness _ d)
  have step (i j) (ui : x≤i) (ij : i<j) (hi : j<c-2)
      (oi : i%2=1) (oj : j%2=1) (pi : P (a+i)) (pj : P (a+j)) : f i<f j := by
    have a1 := (ok i (by omega)).2.1
    have a2 := ok j (by omega)
    by_cases g : i<e
    · by_cases t : f i<f j
      · exact t
      exact False.elim (a2.2.2.2 (i+1) (by omega) (by omega)
        ⟨by omega,by omega,left _ ui g oi pi⟩)
    have eq:=right (a+(j-1)) (by omega) (by omega) (by omega)
    rw [show a+(j-1)+1=a+j by omega] at eq
    by_cases t : f i<f j
    · exact t
    exact False.elim (a2.2.2.2 (j-1) (by omega) (by omega) ⟨by omega,by omega,eq.mpr pj⟩)
  refine ⟨f,?_⟩
  intro i u h p oi
  obtain ⟨a,b,⟨_,g,t⟩,_⟩:=ok i (by omega)
  refine ⟨a,b,g,t,?_⟩
  intro j y z q oj eq
  by_cases d : i<j
  · have :=step i j u d z oi oj p q;omega
  by_cases e : j<i
  · have :=step j i y e h oj oi q p;omega
  omega

theorem First.mate (s : Size a c) (f : First a c h e P) (v : x<h) (o : x%2=0) :
    EvenMate a c x P := by
  have := f.top;have :=f.stock.odd;have :=f.stock.stop
  refine Parcel.mate s o (by omega) f.stock.odd f.stock.stop (f.prefixB _ v) ?_ f.stock.aligned
  intro i l v o p
  have q := (f.bp s) (a+i) (by omega) (by omega) (by omega)
  rw [Nat.add_assoc] at q;exact q.mp p

theorem sameMate (h : EvenMate a c x P)
    (v : ∀ i, x≤i → i<c-2 → (Q (a+i) ↔ P (a+i))) : EvenMate a c x Q := by
  obtain ⟨f,g⟩:=h
  refine ⟨f,?_⟩
  intro i l r q o
  obtain ⟨m,b,t,p,u⟩:=g _ l r ((v _ l r).mp q) o
  exact ⟨m,b,t,(v _ m (by omega)).mpr p,fun j d u' w=>u j d u' ((v _ d u').mp w)⟩

#print axioms First.mate
end
end NearPass.Hinge.Parcel
