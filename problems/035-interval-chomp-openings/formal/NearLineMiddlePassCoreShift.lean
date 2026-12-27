import NearLineMiddlePassCorePen
import NearLineMiddleProtectedHingeSpec
namespace NearPass.Fold
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Anchor

theorem splitStrip (d : Domino P l r) (e : r%2≠l%2) (n : ¬P (r-1)) :
    pairs P l (r-1) ∨ ∃ w, l+2≤w ∧ w<r-1 ∧ w%2=l%2 ∧ P w ∧ ∀ z, w<z → z<r → ¬P z := by
  obtain ⟨x,j,k,h,p,g,v⟩ := d
  by_cases f : pop P (x+1) r=0
  · left
    intro t b u o
    by_cases m : t<x
    · exact p t b m o
    have ne : ¬P t := by
      by_cases w : x=t
      · exact w ▸ g
      exact popVoid f (by omega) (by omega)
    exact iff_of_false ne (popVoid f (by omega) (by omega))
  obtain ⟨w,a,b,t,m⟩ := Hall.maxPoint f
  have q : w%2=l%2 := by
    by_cases g : w%2=l%2
    · exact g
    exact False.elim (m (w+1) (by omega) (by omega) ((v _ a b (by omega)).mp t))
  have : w≠r-1 := fun e=>n (e ▸ t)
  exact .inr ⟨w,by omega,by omega,q,t,m⟩

theorem Core.shift (s : Size a c) (f : Core a c i P)
    (l : 2≤t) (u : t<h-1) (e : t%2=0) (v : h<c-2) (o : h%2=1)
    (p : P (3*a+t)) (n : ∀ z, 3*a+t<z → z<3*a+h → ¬P z) :
    let Q := duo a c P (2*a+h) (a+(c-1+t))
    Hinge.Shift a c h t Q ∧ ∀ z, Q z → z≤3*a+t := by
  have := s.width;have := s.offset;have := s.even
  intro Q
  have hi : ∀ z, Q z → 3*a≤z → z=3*a+t := by
    intro z q r
    have := q.1.2;have := q.2;unfold D at *
    by_cases g : z=3*a+t
    · exact g
    exact False.elim (n _ (by omega) (by omega) q.1.1)
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),l,e,u,v,o,?_,?_,
    ⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩,?_,?_⟩,?_⟩
  · intro j b;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (f.fullB _ (by omega) (by omega))];omega
  · intro j b;unfold Q;rw [duoEq];unfold D
    exact ⟨by omega,fun d=>⟨f.before s (by omega) (by omega),by omega⟩⟩
  · intro j b k x
    exact iff_of_false (fun p=>by have := hi _ p (by omega);omega) (fun p=>by have := hi _ p (by omega);omega)
  · intro z p;by_cases g : z<3*a
    · omega
    exact .inr (.inl (hi _ p (by omega)))
  intro z p;by_cases g : z<3*a
  · omega
  exact Nat.le_of_eq (hi _ p (by omega))

theorem Core.shiftEnd (s : Size a c) (f : Core a c i P) (law : Hinge.SingleLaw a c)
    (d : Domino P (3*a) (3*a+(c-3))) (n : ¬P (3*a+(c-4))) :
    pairs P (3*a) (3*a+(c-4)) ∨ ¬goodAt a c off P (2*a+(c-3)) := by
  have := s.width;have := s.offset;have := s.even
  have eq : 3*a+(c-3)-1=3*a+(c-4) := by omega
  rcases splitStrip d (by omega) (by rwa [eq]) with y | ⟨w,b,m,q,p,g⟩
  · rw [eq] at y;exact .inl y
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 3*a≤w by omega)
  exact .inr (refute (y:=a+(c-1+t)) ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),
    by
    have z := f.shift (h:=c-3) s (by omega) (by omega) (by omega) (by omega) (by omega) p g
    exact law z.1 z.2⟩)

#print axioms Core.shiftEnd

end
end NearPass.Fold
