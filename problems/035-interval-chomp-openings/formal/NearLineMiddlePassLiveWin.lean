import NearLineMiddlePassLiveSplit
namespace NearPass.Wing
open Interval NearRim Band Hall
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem Live.split (s : Size a c) (f : Live a c r P) (p : P (a+i))
    (l : 0<i) (u : i<c-2) (e : T a P i%2=0) :
    ∃ y, cut a c P (a+i) y ∧ Live a c r (duo a c P (a+i) y) := by
  have := s.width;have := s.offset; have := f.lt;have := f.odd
  by_cases d : i<r
  · have z : i%2=0 := by
      by_cases t : i%2=1
      · have o := oddOffset s l u t f.origin (f.cstep.sub (by omega) (by omega) rfl)
        omega
      omega
    have q : P (a+(i-1)) := by
      apply (f.bstep _ (by omega) (by omega) (by omega)).mpr
      rwa [show a+(i-1)+1=a+i by omega]
    exact ⟨_,survives q (by omega) (by omega),f.remove s p q l u (by omega) (.inl ⟨d,by omega,by omega⟩)⟩
  have v := oddOffset s f.pos f.lt f.odd f.origin f.cstep
  have w : pop P (2*a+r) (2*a+i)≠0 := by
    unfold T at e v
    rw [Gap.add _ (j:=2*a+r) (by omega) (by omega)] at e
    omega
  obtain ⟨z,b,h,y⟩ := popPoint w
  have g : z≠2*a+r := fun e => f.gap (e ▸ y)
  have q := Hall.forced (i:=r+1) s f.toFrame y (by omega) (by omega) (by omega) (by unfold k;omega)
  have b' := Hall.forced (i:=r) s f.toFrame y (by omega) (by omega) (by omega) (by unfold k;omega)
  exact ⟨_,survives q (by omega) (by omega),f.remove s p q l u (by omega) (.inr ⟨rfl,by omega,b'⟩)⟩

theorem Live.win (s : Size a c) (f : Live a c r P) : Loss a c off P := by
  have := s.width;have := s.offset
  induction e : count P (4*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    have := f.lt
    apply recursion.mpr
    refine ⟨fun t=>t,?_⟩
    rintro ⟨x,p,w⟩
    have lt : ∀ z, P z → z<4*a := fun _ q=>by have := f.zone _ q;omega
    have go : (∃ y, cut a c P x y ∧ Live a c r (duo a c P x y)) → False := by
      rintro ⟨y,q,g⟩
      have h := dropSize a c p _ (lt x p)
      have d := dropSize a c q _ (lt y q.1)
      exact done q (ih _ (by omega) g rfl) w
    by_cases j : x<a
    · exact safe s f.toFrame f.zero f.prev f.last f.left x j ⟨p,w⟩
    by_cases l : 2*a<x
    · exact go (f.cd s p l)
    by_cases u : x=2*a
    · subst x
      have z := f.near s (i:=a-1) (by omega) (by omega) (by rw [show a+(a-1)=2*a-1 by omega];exact f.last)
      exact refute z.2 ⟨p,w⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt j)
    by_cases t : i=0
    · subst i;exact refute (f.atZero s) ⟨p,w⟩
    by_cases v : i<c-2
    · by_cases h : T a P i%2=1
      · exact refute (lowAttack s f.toFrame f.origin f.last f.left v p (.inl h)) ⟨p,w⟩
      exact go (f.split s p (by omega) v (by omega))
    exact refute (f.near s (by omega) (by omega) p).1 ⟨p,w⟩

#print axioms Live.win

end
end NearPass.Wing
