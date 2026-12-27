import MiddleSwitchBareCross
namespace Screen.Coast.Shear
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile
open Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j x y t m s b d : Nat} {P : Board} {f : Nat → Joint}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000


structure Rows (f : Nat → Joint) (k n i j x y : Nat) : Prop where
  li : 2≤i
  ij : i<j
  g : ∀ v, 1≤v → v≤n → f v ∈ glyphs
  q : ∀ v, 1≤v → v≤n → ((f v).q=true ↔ v≠1 ∧ v≠i ∧ v≠j ∧ v≠x ∧ v≠y)
  h : ∀ v, 1≤v → v≤n → ((f v).h=true ↔ v≠n ∧ k+v≠x ∧ k+v≠y)

theorem Rows.pick (w : Rows f k n i j x y) {u : Joint} (g : u ∈ glyphs)
    (d : 1≤t) (l : t≤n)
    (q : (v : Nat) → v=t → (u.q = true ↔ v≠1 ∧ v≠i ∧ v≠j ∧ v≠x ∧ v≠y))
    (h : (v : Nat) → v=t → (u.h = true ↔ v≠n ∧ k+v≠x ∧ k+v≠y)) :
    f t=u := by
  have z:=w.g t d l
  have eq := (w.q t d l).trans (q t rfl).symm
  have eh := (w.h t d l).trans (h t rfl).symm
  generalize f t=b at z eq eh ⊢
  simp only [glyphs,List.mem_cons,List.not_mem_nil,or_false] at g z
  rcases z with rfl|rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl|rfl <;>
    first | rfl | simp at eq eh

theorem Rows.center (w : Rows f k n i j x y) (l : t<n) (lb : 1≤b)
    (aa : t<x) (bb : t<y)
    (h : ∀ v, 1≤v → v≤t → (k+v≠x ∧ k+v≠y ↔ v≠b)) :
    Plain f i j b t := by
  refine ⟨w.li,w.ij,lb,fun v d u=> w.g v d (by omega),?_,?_⟩
  · intro v d u
    rw [w.q v d (by omega)]
    omega
  · intro v d u
    rw [w.h v d (by omega),and_iff_right (by omega : v≠n)]
    exact h v d u

theorem Rows.pairAt (w : Rows f k n i j x y) (d : 1≤t) (l : t≤n)
    (q : ¬(t≠1 ∧ t≠i ∧ t≠j ∧ t≠x ∧ t≠y)) (h : ¬(t≠n ∧ k+t≠x ∧ k+t≠y)) : f t=Profile.pair :=
  w.pick (by decide) d l (by intro u e; subst u; simpa [Profile.pair] using q)
    (by intro u e; subst u; simpa [Profile.pair] using h)

theorem Rows.firstAt (w : Rows f k n i j x y) (d : 1≤t) (l : t≤n)
    (q : t≠1 ∧ t≠i ∧ t≠j ∧ t≠x ∧ t≠y) (h : ¬(t≠n ∧ k+t≠x ∧ k+t≠y)) : f t=Profile.first :=
  w.pick (by decide) d l (by intro u e; subst u; simpa [Profile.first] using q)
    (by intro u e; subst u; simpa [Profile.first] using h)

theorem Rows.behindHAt (w : Rows f k n i j x y) (d : 1≤t) (l : t≤n)
    (q : ¬(t≠1 ∧ t≠i ∧ t≠j ∧ t≠x ∧ t≠y)) (h : t≠n ∧ k+t≠x ∧ k+t≠y) : f t=behindH :=
  w.pick (by decide) d l (by intro u e; subst u; simpa [behindH] using q)
    (by intro u e; subst u; simpa [behindH] using h)

theorem Rows.solidAt (w : Rows f k n i j x y) (d : 1≤t) (l : t≤n)
    (q : t≠1 ∧ t≠i ∧ t≠j ∧ t≠x ∧ t≠y) (h : t≠n ∧ k+t≠x ∧ k+t≠y) : f t=solid :=
  w.pick (by decide) d l (by intro u e; subst u; simpa [solid] using q)
    (by intro u e; subst u; simpa [solid] using h)

theorem starts (r : (s,0) ∈ rim) : s=7 := by
  simp [rim] at r
  exact r

theorem starts' (r : (s,1) ∈ rim) : s=15 ∨ s=16 := by
  simp [rim] at r
  exact r

#print axioms Rows.pick
#print axioms Rows.center
end
end Screen.Coast.Shear

