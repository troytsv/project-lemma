module

public import Lemma031.Picks78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

theorem five_sum78 {R : Type} [AddCommMonoid R] (g : Edge → R)
    {A : Family} (size : A.card = 5) {a b c d e : Edge} (enum : A = {a,b,c,d,e}) :
    (∑ q ∈ A, g q) = g a + (g b + (g c + (g d + g e))) := by
  rw [enum] at size ⊢
  have nd : [a,b,c,d,e].Nodup := by
    change (([a,b,c,d,e] : List Edge) : Multiset Edge).Nodup
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    change [a,b,c,d,e].toFinset.card = [a,b,c,d,e].length
    simpa using size
  obtain ⟨h1,r1⟩ := List.nodup_cons.mp nd
  obtain ⟨h2,r2⟩ := List.nodup_cons.mp r1
  obtain ⟨h3,r3⟩ := List.nodup_cons.mp r2
  have na : a ∉ ({b,c,d,e} : Family) := by simpa using h1
  have nb : b ∉ ({c,d,e} : Family) := by simpa using h2
  have nc : c ∉ ({d,e} : Family) := by simpa using h3
  have ne : d ≠ e := by simpa using r3
  rw [sum_insert na,sum_insert nb,sum_insert nc,sum_pair ne]

set_option maxHeartbeats 420000 in
/-- Record the three actual quints, so that restrictions on simple pairs
refer to the same choice of labels as the load equality. -/
theorem three_pick {a b c d e : Edge} (enum : z.G = {a,b,c,d,e})
    {x : Site} (h : x ∈ z.triples) (P : ℝ → Prop) (u : P (load z.G z.w x)) :
    x ∈ a ∧ x ∈ b ∧ x ∈ c ∧ P (z.w a+z.w b+z.w c) ∨
    x ∈ a ∧ x ∈ b ∧ x ∈ d ∧ P (z.w a+z.w b+z.w d) ∨
    x ∈ a ∧ x ∈ b ∧ x ∈ e ∧ P (z.w a+z.w b+z.w e) ∨
    x ∈ a ∧ x ∈ c ∧ x ∈ d ∧ P (z.w a+z.w c+z.w d) ∨
    x ∈ a ∧ x ∈ c ∧ x ∈ e ∧ P (z.w a+z.w c+z.w e) ∨
    x ∈ a ∧ x ∈ d ∧ x ∈ e ∧ P (z.w a+z.w d+z.w e) ∨
    x ∈ b ∧ x ∈ c ∧ x ∈ d ∧ P (z.w b+z.w c+z.w d) ∨
    x ∈ b ∧ x ∈ c ∧ x ∈ e ∧ P (z.w b+z.w c+z.w e) ∨
    x ∈ b ∧ x ∈ d ∧ x ∈ e ∧ P (z.w b+z.w d+z.w e) ∨
    x ∈ c ∧ x ∈ d ∧ x ∈ e ∧ P (z.w c+z.w d+z.w e) := by
  have cnt := five_sum78 (fun q => if x ∈ q then (1:ℕ) else 0) z.full enum
  have wt := five_sum78 (fun q => if x ∈ q then z.w q else 0) z.full enum
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at cnt
  rw [← sum_filter] at wt
  have three : deg z.G x = 3 := (mem_filter.mp h).2
  change deg z.G x = _ at cnt
  rw [three] at cnt
  change load z.G z.w x = _ at wt
  rw [wt] at u
  by_cases ha : x ∈ a <;> by_cases hb : x ∈ b <;> by_cases hc : x ∈ c <;>
    by_cases hd : x ∈ d <;> by_cases he : x ∈ e <;>
    norm_num [ha,hb,hc,hd,he] at cnt
  all_goals simpa only [ha,hb,hc,hd,he,↓reduceIte,add_zero,zero_add,
    ← add_assoc,true_and,false_and,false_or,or_false] using u

def Full (P : ℝ → Prop) (a b c d e : ℝ) : Prop :=
  P (a+b+c) ∨ P (a+b+d) ∨ P (a+b+e) ∨ P (a+c+d) ∨ P (a+c+e) ∨ P (a+d+e) ∨ P (b+c+d) ∨ P (b+c+e) ∨ P (b+d+e) ∨ P (c+d+e)

def SkipCE (P : ℝ → Prop) (a b c d e : ℝ) : Prop :=
  P (a+b+c) ∨ P (a+b+d) ∨ P (a+b+e) ∨ P (a+c+d) ∨ P (a+d+e) ∨ P (b+c+d) ∨ P (b+d+e)

def SkipDE (P : ℝ → Prop) (a b c d e : ℝ) : Prop :=
  P (a+b+c) ∨ P (a+b+d) ∨ P (a+b+e) ∨ P (a+c+d) ∨ P (a+c+e) ∨ P (b+c+d) ∨ P (b+c+e)

def OffTwo (P : ℝ → Prop) (a b c d e : ℝ) : Prop :=
  P (a+b+c) ∨ P (a+b+d) ∨ P (a+c+d) ∨ P (b+c+d) ∨ P (c+d+e)

def LeftPath (P : ℝ → Prop) (a b c d e : ℝ) : Prop :=
  P (a+b+c) ∨ P (a+b+d) ∨ P (b+c+e) ∨ P (b+d+e)

def RightPath (P : ℝ → Prop) (a b c d e : ℝ) : Prop :=
  P (a+b+c) ∨ P (a+b+d) ∨ P (a+c+e) ∨ P (a+d+e)

end Stars15.Frame78
