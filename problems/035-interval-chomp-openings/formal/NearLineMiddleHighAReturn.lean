import NearLineMiddleHighASolo
namespace NearPass.High
open Interval NearRim
noncomputable section
variable {a c i j x y z b r t : Nat} {P : Board}

theorem pairGround (s : Size a c) (u : Solo a c b P) (p : P x) (l : k a c+b<x) (h : x<a)
    (e : pop P (k a c+b+1) a%2=0) :
    ∃ y, cut a c P x y ∧ Solo a c b (duo a c P x y) := by
  obtain ⟨y,i,j,g,ne⟩ := popOther (by omega) h p e
  have q := survives (a:=a) (c:=c) (x:=x) g ne (by omega)
  have d := u.field.cutAt (Nat.zero_le x)
  have n := u.n; have := ground_one h p c; have := ground_one j q c
  have := s.width; have := s.offset
  refine ⟨_,q,⟨d.cutAt (Nat.zero_le _),u.low,by unfold duo; omega,?_,fun z r => u.span z r.1.1,?_,.inl ?_⟩⟩
  · unfold U duo; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact u.total
  · exact ⟨⟨u.top,by unfold D; omega⟩,by unfold D; omega⟩
  have := dPop (a:=a) (c:=c) (l:=k a c+b+1) (by omega) (by omega) h p
  have := dPop (a:=a) (c:=c) (by omega) i j q
  unfold duo; omega

theorem single (s : Size a c) (u : Solo a c b P) : Loss a c off P := by
  have := s.offset; have := s.width
  induction e : count P (2*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    apply recursion.mpr
    refine ⟨fun t => t,?_⟩
    rintro ⟨x,p,w⟩
    rcases u.span x p with h|⟨l,h⟩|h
    · by_cases v : x≤b ∨ b<x ∧ x<d a c
      · exact soloA s u p h v w
      have t : k a c≤x := by
        have m := u.field.1 x p; unfold first hole at m; unfold d at v; unfold k; omega
      by_cases j : x≤k a c+b
      · exact soloHead s u t (.inl j) w
      rcases u.exit with q|⟨t,l,r,g,d⟩
      · obtain ⟨y,g,d⟩ := pairGround s u p (by omega) h q
        have := u.low; have := u.span y g.1
        have f : y<2*a := by unfold k at *; omega
        have lt := Nat.lt_trans (dropSize a c g _ f) (dropSize a c p (2*a) (by omega))
        exact (recursion.mp w).2 ⟨_,g,ih _ (e ▸ lt) d rfl⟩
      exact soloSparse s u p (by omega) h l r g d w
    · exact soloB s u p (by omega) h w
    exact soloHead s u (by omega) (.inr h) w

theorem coveredOdd (s : Size a c) (u : Win a c r P) (f : FanLaw a c) :
    U a P (k a c)%2=1 := by
  have := s.offset; have := s.width; have := u.lt
  have v := far s u f
  have t : 0<r := by
    obtain ⟨x,i,j,_⟩ := popPoint (show pop P (a+k a c) (a+k a c+r)≠0 by omega)
    omega
  have p := survives (a:=a) (c:=c) (x:=k a c+r)
    (u.base (k a c) (by unfold k; omega) (.inr (by unfold k; omega))) (by omega) (by unfold k; omega)
  have d := (u.field.cutAt (Nat.zero_le (k a c+r))).cutAt (Nat.zero_le (k a c))
  have w : nested a c (duo a c P (k a c+r) (k a c)) := by
    intro z g; have := noC s u g.1; have := g.2
    unfold D k at *; omega
  have g : above a (duo a c P (k a c+r) (k a c))=U a P (k a c) := by
    unfold above
    rw [Gap.add _ (j:=a+k a c) (by omega) (by unfold k; omega),
      pop0 (l:=a+k a c) (by intro z i j q; have := w z q; unfold k at i; omega),Nat.add_zero]
    apply popEq; intro z i j
    exact ⟨fun t => t.1.1,fun t => ⟨⟨t,by unfold D k at *; omega⟩,by unfold D k at *; omega⟩⟩
  by_cases e : U a P (k a c)%2=0
  · exact False.elim (u.stop ⟨p,(nest s d w).mpr ⟨evenGround s u (by unfold k;omega) p,by unfold duo at g; rwa [g]⟩⟩)
  omega

#print axioms single
end
end NearPass.High
