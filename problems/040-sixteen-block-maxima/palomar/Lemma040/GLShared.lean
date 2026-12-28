module

public import Lemma040.GLFault

@[expose] public section

namespace Capacity16.Grid
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2400

variable {T : Family} {w : Mask → Nat} {m h i j z b : Nat} {X Y R U : Mask}

theorem one_mask (T : Family) (w : Mask → Nat) (x : X ∈ T) :
    (∑ S ∈ T, if S = X then w S else 0) = w X := by
  have e : T.filter (fun S => S = X) = {X} := by
    ext S
    simp only [mem_filter,mem_singleton]
    exact ⟨fun h => h.2, fun p => ⟨p.symm ▸ x,p⟩⟩
  rw [← sum_filter,e,sum_singleton]

/-- A repeated tag leaves no slack. Both points on the opposite hub must visit
the unused cell z. This counts diagonal triples on either hub if present. -/
theorem Fault.shared (f : Fault T X i R z) (d : View T w m h) (y : Y ∈ T)
    (off : cell Y ∉ lines) (ne : X ≠ Y) (eq : tag X = tag Y) :
    ∀ S ∈ T, opp i ∈ S → z ∈ cell S := by
  let used (S : Mask) := if opp i ∈ S ∧ z ∈ cell S then w S else 0
  have le : ∀ S ∈ T,
      (if z ∈ cell S then w S else 0) + (if S = X then w S else 0) + (if S = Y then w S else 0)
        ≤ (if tag S = tag X then w S else 0) + used S := by
    intro S s
    by_cases x : S = X
    · subst S
      simp only [ite_eq_right f.hole,ite_eq_right ne,Nat.zero_add,Nat.add_zero]
      exact Nat.le_add_right _ _
    rw [ite_eq_right x,Nat.add_zero]
    by_cases e : S = Y
    · subst S
      rw [ite_eq_left rfl,ite_eq_left eq.symm]
      by_cases p : z ∈ cell Y
      · have hub := ((f.through d y p).resolve_right (fun v => off v.1)).2
        rw [ite_eq_left p,show used Y = w Y by exact ite_eq_left ⟨hub,p⟩]
      rw [ite_eq_right p,Nat.zero_add]
      exact Nat.le_add_right _ _
    rw [ite_eq_right e,Nat.add_zero]
    by_cases p : z ∈ cell S
    · rw [ite_eq_left p]
      rcases f.through d s p with ⟨_,hub⟩ | ⟨_,te⟩
      · rw [show used S = w S by exact ite_eq_left ⟨hub,p⟩]
        exact Nat.le_add_left _ _
      rw [ite_eq_left te]
      exact Nat.le_add_right _ _
    rw [ite_eq_right p]
    exact Nat.zero_le _
  have cnt := sum_le_sum le
  have tagc := d.tm X f.mem
  have visits := d.visits z f.isCell
  rw [sum_crossing] at visits
  rw [sum_filter] at tagc
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,visits,one_mask T w f.mem,one_mask T w y] at cnt
  have ul : ∀ S ∈ T, used S ≤ (if opp i ∈ S then w S else 0) := by
    intro S _
    by_cases p : opp i ∈ S
    · rw [ite_eq_left p]
      unfold used
      split
      · exact Nat.le_refl _
      exact Nat.zero_le _
    simp only [used,p,false_and,ite_false]
    exact Nat.le_refl _
  have us := sum_le_sum ul
  have cap := d.hub (opp i) (hub_facts f.hub).2.1
  rw [sum_tower] at cap
  have := d.pos X f.mem
  have := d.pos Y y
  have := d.lim
  have same : (∑ S ∈ T, used S) = (∑ S ∈ T, if opp i ∈ S then w S else 0) := by omega
  intro S s p
  by_contra bad
  have es := terms_eq ul same s
  rw [ite_eq_left p,show used S = 0 by exact ite_eq_right (fun l => bad l.2)] at es
  exact (Nat.ne_of_gt (d.pos S s)) es.symm

theorem Fault.singleton (f : Fault T X i R z) (d : View T w m h)
    (all : ∀ S ∈ T, i ∈ S → b ∈ cell S) : b ∈ cell X ∧ b ∉ R := by
  refine ⟨all X f.mem f.used,?_⟩
  intro br
  have inc : tower T i ⊆ {X} := by
    intro S hs
    obtain ⟨s,is'⟩ := mem_filter.mp hs
    apply mem_singleton.mpr
    by_contra ne
    exact disjoint_left.mp (f.alone d s is' ne) (all S s is') br
  have le : h ≤ ∑ S ∈ ({X} : Family), w S := by
    rw [←d.hub i f.hub]
    exact sum_le_sum_of_subset inc
  rw [sum_singleton] at le
  obtain ⟨_,_⟩ := f.unit d
  omega

/-- The repeated-tag pair can neither be on the same hub nor on opposite hubs. -/
theorem Fault.different (f : Fault T X i R z) (g : Fault T Y j U b)
    (d : View T w m h) (ne : X ≠ Y) : tag X ≠ tag Y := by
  intro eq
  have sx := f.shared d g.mem g.off ne eq
  have sy := g.shared d f.mem f.off ne.symm eq.symm
  rcases (hub_facts f.hub).2.2.2.2 j g.hub with same | op
  · subst j
    obtain ⟨V,L,c,u⟩ := f.other d
    obtain ⟨x1,x2⟩ := u.singleton d sx
    obtain ⟨y1,y2⟩ := u.singleton d sy
    have zb := u.unique z x1 x2 b y1 y2
    subst b
    have ru := (show ∀ l ∈ hubs, ∀ P ∈ side l, ∀ Q ∈ side l, ∀ t ∈ P, t ∈ Q → P = Q
      by decide) i f.hub R f.strip U g.strip z f.onR g.onR
    subst U
    have e := disjoint_iff_inter_eq_empty.mp (f.alone d g.mem g.used ne.symm)
    have := g.two
    rw [e,card_empty] at this
    omega
  subst j
  rw [(hub_facts f.hub).2.2.1] at sy
  obtain ⟨zy,zu⟩ := g.singleton d sx
  have n := (f.singleton d sy).2
  apply n
  exact g.across z zy zu R (by rw [(hub_facts f.hub).2.2.1]; exact f.strip) f.onR

end Capacity16.Grid
