import NearLineMiddlePassIndexLast
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Anchor

theorem Scar.lowB (s : Size a c) (f : Scar a c i P)
    (l : 2≤t) (u : t<c-2) (e : t%2=0) : ¬goodAt a c off P (a+t) := by
  have := s.width;have := s.offset
  apply f.tiny s l u e
  by_cases n : P (3*a)
  · have b : ∀ z, 3*a≤z → z<3*a+t → P z := by
      intro z j r;by_cases g : z=3*a
      · exact g.symm ▸ n
      exact f.lowD _ (by omega) (by omega)
    exact .inl ⟨b _ (by omega) (by omega),fun _ j k h=>iff_of_true (b _ j k) (b _ (by omega) (by omega))⟩
  exact .inr ⟨3*a,by omega,by omega,rfl,by intro z l h;omega,n,
    fun _ j k h=>iff_of_true (f.lowD _ (by omega) (by omega)) (f.lowD _ (by omega) (by omega))⟩

theorem Scar.atP (s : Size a c) (f : Scar a c i P)
    (u : ¬P (3*a-1)) (n : ¬P (3*a)) (d : 1≤t) (h : t<c-2) :
    pair a c P (a+(c-2)) (3*a+t) := by
  have := s.width;have := s.offset;have := s.even
  apply f.stepD s (by omega) (by omega) (by omega) (fun _=>u)
    (by omega) h (f.lowD _ (by omega) (by omega))
  refine .inl ⟨h,?_,.inl rfl⟩
  unfold LowParity
  rw [show 3*a+(c-2-(c-1))=3*a by omega,Gap.add _ (j:=3*a+1) (by omega) (by omega),
    pop0 (l:=3*a) (by intro z j v p;exact n ((show z=3*a by omega) ▸ p)),
    popfull (l:=3*a+1) (fun _ _ _=>f.lowD _ (by omega) (by omega))]
  omega

theorem Scar.pairB (s : Size a c) (f : Scar a c i P) (p : P (3*a+(c-2)))
    (l : c-1<t) (u : t<(c-2)+(c-1)) (e : t%2=0)
    (j : t-(c-1)≤x) (v : x<c-2) : pair a c P (a+t) (3*a+x) := by
  have := s.width;have := s.offset;have := s.even
  apply f.stepD s (by omega) u e (by omega)
    j (by omega) (f.lowD _ (by omega) (by omega))
  refine .inl ⟨v,?_,.inr p⟩
  unfold LowParity
  rw [popfull (fun _ _ _=>f.lowD _ (by omega) (by omega))]
  omega

theorem Scar.rowB (s : Size a c) (f : Scar a c i P) (p : P (3*a+(c-2)))
    (g : P (3*a-3) → k a c<i) (o : P (3*a) → P (3*a-1)) (w : x<2*a) :
    ¬goodAt a c off P x := by
  have := s.width;have := s.offset
  refine f.noB s (fun _ l u e=>f.lowB s l u e) ?_ ?_ (f.last s g) w
  · intro n;exact refute (f.atP s n (mt o n) (by omega : 1≤1) (by omega)).1
  intro t l r e
  exact refute (f.pairB s p l r e (Nat.le_refl _) (by omega)).1

theorem Scar.xPair (s : Size a c) (f : Scar a c i P)
    (d : P (3*a)) (p : P (3*a-1)) : pair a c P (a+(c-2)) (3*a-1) := by
  have := s.width;have := s.offset
  have z := initialZone (P:=first a c) s ⟨fun _ p=>p,fun _ _ p=>p,fun _ _ _ p _=>p⟩
  have w := z.xPair s (common s).mid (.inr (by omega)) (.inr (by omega))
  have g : duo a c (first a c) (a+(c-2)) (3*a-1)=duo a c P (a+(c-2)) (3*a-1) := by
    funext t;apply propext;rw [duoEq,duoEq]
    refine ⟨fun y=>⟨?_,y.2⟩,fun y=>⟨f.field.1 _ y.1,y.2⟩⟩
    have := y.2;unfold D at this
    by_cases l : t<a
    · exact f.base _ l y.1
    by_cases k : t<3*a
    · exact f.row s _ (by omega) (by omega)
    by_cases j : t=3*a
    · exact j.symm ▸ d
    exact f.lowD _ (by omega) (by omega)
  apply reverseB s (by omega) (by omega) (by omega) (f.fullB _ (by omega) (by omega)) p (by unfold D;omega)
  rw [←g];exact w.1.2

#print axioms Scar.rowB

end
end NearPass.Index
