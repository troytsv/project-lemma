import NearLineMiddleHighABandNear
namespace NearPass.Band
open Interval NearRim
noncomputable section
variable {a c i j x y z b r t : Nat} {P : Board}

namespace Mid

theorem Rail.step (s : Size a c) (u : Rail a c P)
    (p : P x) (q : P y) (l : a≤x) (r : x<2*a) (i : a≤y) (j : y<2*a) (e : x≠y)
    (v : (y=x+1 ∧ x%2=a%2) ∨ (a+(c-2)≤x ∧ a+(c-2)≤y))
    (z : ∀ t, duo a c P x y t → t<2*a+(c-2)) : Rail a c (duo a c P x y) := by
  have := s.offset; have := s.width; have := s.even
  have w : pairs (duo a c P x y) (2*a) (2*a+(c-2)) := by
    rcases v with ⟨h,k'⟩|⟨v₁,v₂⟩
    · exact u.row.restrict (by omega) (i:=min x y+a)
        (fun _ g b => prefixC s l r i j g (by unfold k; omega)) (by omega)
    apply u.row.byEq (by omega)
    intro t g b
    rw [prefixC s l r i j g (by unfold k; omega)]; exact and_iff_left (by omega)
  refine ⟨duoFrame u.frame l i, fun _ h => u.zone _ h.1.1,?_,w,fun h=>u.last h.1.1,?_,?_,?_⟩
  · rcases v with ⟨rfl,g⟩|⟨v₁,v₂⟩
    · exact u.left.drop (by omega) (fun _ _ h => duoBefore (by omega) (by omega)) g
    exact u.left.byEq (by omega) (fun _ _ h => duoSame (by omega) (by omega) (by omega) (by omega))
  · have g := duoCount (a:=a) p q e l r i j (by omega) c
    have := u.count; unfold above at *; omega
  · unfold T
    rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),
      pop0 (l:=2*a+(c-2)) (by intro t g _ h; have := z t h; omega),Nat.add_zero]
    exact w.even (by omega)
  intro t g h
  have m := (prefixC (P:=P) s l r i j h (u.zone t g.1.1)).mp g
  exact (prefixC s l r i j (Nat.le_refl _) (by unfold k; omega)).mpr ⟨u.fst t g.1.1 h,by omega⟩

theorem Rail.high (s : Size a c) (u : Rail a c P) (p : P x) (l : a+(c-2)≤x) (r : x<2*a) :
    ∃ y, P y ∧ y≠x ∧ a+(c-2)≤y ∧ y<2*a ∧ Rail a c (duo a c P x y) := by
  have := s.offset;have := s.width;have := s.even
  have h : pop P (a+(c-2)) (2*a)%2=0 := by
    have e := u.count; have := u.left.even (by omega)
    unfold above at e
    rw [Gap.add _ (j:=a+(c-2)) (by omega) (by omega)] at e
    omega
  by_cases z : P (a+(c-2)) ∧ x≠a+(c-2)
  · refine ⟨_,z.1,z.2.symm,Nat.le_refl _,by omega,u.step s p z.1 (by omega) r (by omega) (by omega)
      z.2 (.inr ⟨l,by omega⟩) ?_⟩
    intro t g; have := u.zone _ g.1.1; have := g.2; unfold k D at *; omega
  obtain ⟨y,i,j,q,e⟩ := popOther l r p h
  refine ⟨_,q,e,i,j,u.step s p q (by omega) r (by omega) j e.symm (.inr ⟨l,i⟩) ?_⟩
  intro t g
  by_cases b : t<2*a+(c-2)
  · exact b
  have k' := u.zone _ g.1.1
  have w := u.frame.field.2.2 _ g.1.1 (a+(c-2)) (.inr (by omega)) (by unfold D k at *;omega)
  have := g.1.2; exact False.elim (z ⟨w,by unfold D k at *; omega⟩)

theorem rail (s : Size a c) (hl : HighLaw a c) (hall : HallLaw a c)
    (u : Rail a c P) : Loss a c off P := by
  have := s.offset;have := s.width;have := s.even
  induction eq : count P (3*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    have go {x y} (p : P x) (q : P y) (l : a≤x) (h : x<2*a) (i : a≤y) (j : y<2*a)
        (e : x≠y) (g : Rail a c (duo a c P x y)) : pair a c P x y := by
      have f := dropSize a c p (3*a) (by omega)
      have k := dropSize a c (survives (a:=a) (c:=c) q e.symm (by omega)) (3*a) (by omega)
      exact both p q e (by omega) (by omega) (ih _ (Nat.lt_trans k (eq ▸ f)) g rfl)
    apply recursion.mpr; refine ⟨fun t => t,?_⟩
    rintro ⟨x,p,w⟩
    by_cases l : x<a
    · exact u.free s hl x l ⟨p,w⟩
    by_cases h : x<2*a
    · apply (recursion.mp w).2
      by_cases v : x<a+(c-2)
      · obtain ⟨i,d,t,e,q,b,r⟩ := u.left.mate p (by omega) v (by omega)
        have g := go q b d (by omega) (by omega) (by omega) (by omega)
          (u.step s q b d (by omega) (by omega) (by omega) (by omega) (.inl ⟨rfl,e⟩)
            (by intro z g; have := g.1.2; have := u.zone z g.1.1;unfold D k at *;omega))
        rcases r with rfl|rfl
        · exact ⟨_,g.1⟩
        exact ⟨_,g.2⟩
      obtain ⟨y,q,e,i,j,g⟩ := u.high s p (by omega) h
      exact ⟨_,(go p q (by omega) h (by omega) j e.symm g).1⟩
    have z := u.fst x p (by omega)
    have := u.zone x p; unfold k at this
    exact meetC s hall u.frame (u.first s z) (fun _ g => .inl (u.zone _ g))
      u.count u.even z (by omega) (by omega) p w

#print axioms rail
end Mid
end
end NearPass.Band
