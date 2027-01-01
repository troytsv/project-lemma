import Twenty

/-!
Count ordered pairs of distinct rows through a point x, weighted by the
number of additional points they share. The lower estimate forces at most
twelve rows through x. Equality forces every distinct pair there to meet twice.
-/

namespace Twenty

open Finset

def through (S : Family) (x : Fin 20) : Family :=
  S.filter (fun B => x ∈ B)

theorem mem_through {S : Family} {x : Fin 20} {B : Row} :
    B ∈ through S x ↔ B ∈ S ∧ x ∈ B := by
  unfold through
  exact mem_filter

def other (x : Fin 20) : Row := univ.erase x

theorem card_other (x : Fin 20) : (other x).card = 19 := by
  rw [other, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]

theorem erase_inter_left (T B : Row) (x : Fin 20) :
    T.erase x ∩ B = (T ∩ B).erase x := by
  ext y
  simp only [mem_erase, mem_inter, and_assoc]

theorem incidences (S : Family) (T : Row) :
    ∑ x ∈ T, (through S x).card = ∑ B ∈ S, (T ∩ B).card := by
  calc
    _ = ∑ x ∈ T, ∑ B ∈ S, if x ∈ B then (1 : ℕ) else 0 := by
      refine sum_congr rfl ?_
      intro x _
      rw [← sum_filter]
      simp only [through, sum_const, Nat.nsmul_eq_mul, Nat.mul_one]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro B _
      have e : T.filter (fun y => y ∈ B) = T ∩ B := by ext y; simp
      rw [← sum_filter, e, sum_const, Nat.nsmul_eq_mul, Nat.mul_one]

/-- With two fixed points, the four remaining places in each row
    must all be different across the rows. -/
theorem pair_bound {C : Family} (h : Packing C) (x : Fin 20) :
    ∀ y ∈ other x, (through (through C x) y).card ≤ 4 := by
  intro y hy
  let S := through (through C x) y
  have yx : y ≠ x := (mem_erase.mp hy).1
  have points : ∀ B ∈ S, B ∈ C ∧ x ∈ B ∧ y ∈ B := by
    intro B hb
    obtain ⟨t, yB⟩ := mem_through.mp hb
    obtain ⟨bc, bx⟩ := mem_through.mp t
    exact ⟨bc, bx, yB⟩
  have four : ∀ B ∈ S, ((other x).erase y ∩ B).card = 4 := by
    intro B hb
    obtain ⟨bc, bx, yB⟩ := points B hb
    rw [erase_inter_left, other, erase_inter_left, univ_inter,
      card_erase_of_mem (mem_erase.mpr ⟨yx, yB⟩), card_erase_of_mem bx, h.1 B bc]
  have one : ∀ z ∈ (other x).erase y, (through S z).card ≤ 1 := by
    intro z hz
    obtain ⟨zy, t⟩ := mem_erase.mp hz
    have zx : z ≠ x := (mem_erase.mp t).1
    refine card_le_one.mpr ?_
    intro B hb D hd
    obtain ⟨bs, bz⟩ := mem_through.mp hb
    obtain ⟨ds, dz⟩ := mem_through.mp hd
    obtain ⟨bc, bx, yB⟩ := points B bs
    obtain ⟨dc, dx, dy⟩ := points D ds
    by_contra ne
    have small := h.2 B bc D dc ne
    have big : 1 < ((B ∩ D).erase x).card := one_lt_card.mpr
      ⟨z, mem_erase.mpr ⟨zx, mem_inter.mpr ⟨bz, dz⟩⟩,
       y, mem_erase.mpr ⟨yx, mem_inter.mpr ⟨yB, dy⟩⟩, zy⟩
    rw [card_erase_of_mem (mem_inter.mpr ⟨bx, dx⟩)] at big
    omega
  have bound := sum_le_sum one
  rw [incidences, sum_congr rfl four, sum_const, sum_const, Nat.nsmul_eq_mul,
    Nat.nsmul_eq_mul, card_erase_of_mem hy, card_other] at bound
  change S.card ≤ 4
  omega

theorem link_mass {C : Family} (h : Packing C) (x : Fin 20) :
    ∑ y ∈ other x, (through (through C x) y).card = (through C x).card * 5 := by
  have five : ∀ B ∈ through C x, (other x ∩ B).card = 5 := by
    intro B hb
    obtain ⟨bc, bx⟩ := mem_through.mp hb
    rw [other, erase_inter_left, univ_inter, card_erase_of_mem bx, h.1 B bc]
  rw [incidences, sum_congr rfl five, sum_const, Nat.nsmul_eq_mul]

def extra (x : Fin 20) (B D : Row) : ℕ :=
  ((other x ∩ B) ∩ D).card

theorem extra_add {x : Fin 20} {B D : Row} (bx : x ∈ B) (dx : x ∈ D) :
    extra x B D + 1 = (B ∩ D).card := by
  rw [extra, other, erase_inter_left, univ_inter, erase_inter_left,
    card_erase_add_one (mem_inter.mpr ⟨bx, dx⟩)]

/-- Count by the extra point y, or by the ordered rows B and D.
    Erasing B from the second choice removes precisely the diagonal. -/
theorem ordered (S : Family) (x : Fin 20) :
    (∑ y ∈ other x, (through S y).card * ((through S y).card - 1)) =
      ∑ B ∈ S, ∑ D ∈ S.erase B, extra x B D := by
  calc
    _ = ∑ y ∈ other x, ∑ B ∈ S,
        if y ∈ B then (through (S.erase B) y).card else 0 := by
      refine sum_congr rfl ?_
      intro y _
      have row : ∀ B ∈ through S y,
          (through (S.erase B) y).card = (through S y).card - 1 := by
        intro B hb
        have e : through (S.erase B) y = (through S y).erase B := by
          ext D
          simp only [mem_through, mem_erase, and_assoc]
        rw [e, card_erase_of_mem hb]
      rw [← sum_filter]
      change _ = ∑ B ∈ through S y, (through (S.erase B) y).card
      rw [sum_congr rfl row, sum_const, Nat.nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro B _
      have e : (other x).filter (fun y => y ∈ B) = other x ∩ B := by ext y; simp
      rw [← sum_filter, e]
      exact incidences (S.erase B) (other x ∩ B)

theorem linear_bound (d : ℕ) (hd : d ≤ 4) : d * 6 ≤ d * (d - 1) + 12 := by
  have cases' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases cases' with rfl | rfl | rfl | rfl | rfl <;> decide

theorem endpoints {b n : ℕ} (cap : b * 5 ≤ 19 * 4)
    (low : b * 5 * 6 ≤ n + 19 * 12) (high : n ≤ b * (b - 1)) :
    b ≤ 12 ∧ (b = 12 → n = b * (b - 1)) := by
  constructor
  · by_contra bad
    have cases' : b = 13 ∨ b = 14 ∨ b = 15 := by omega
    rcases cases' with rfl | rfl | rfl <;> omega
  · intro full
    subst b
    omega

theorem link {C : Family} (h : Packing C) (x : Fin 20) :
    (through C x).card ≤ 12 ∧
    ((through C x).card = 12 → ∀ B ∈ through C x, ∀ D ∈ (through C x).erase B,
      (B ∩ D).card = 2) := by
  let S := through C x
  let visits (B : Row) := ∑ D ∈ S.erase B, extra x B D
  have pair : ∀ y ∈ other x, (through S y).card ≤ 4 := pair_bound h x
  have mass : (∑ y ∈ other x, (through S y).card) = S.card * 5 := link_mass h x
  have cap := sum_le_sum pair
  rw [mass, sum_const, Nat.nsmul_eq_mul, card_other] at cap
  have low : S.card * 5 * 6 ≤ (∑ B ∈ S, visits B) + 19 * 12 := by
    have pointwise : ∀ y ∈ other x,
        (through S y).card * 6 ≤ (through S y).card * ((through S y).card - 1) + 12 :=
      fun y hy => linear_bound _ (pair y hy)
    have t := sum_le_sum pointwise
    have scale : (∑ y ∈ other x, (through S y).card * 6) =
        (∑ y ∈ other x, (through S y).card) * 6 := by
      simpa only [Nat.nsmul_eq_mul] using
        sum_nsmul_assoc (other x) (fun y => (through S y).card) (6 : ℕ)
    rw [scale, mass, sum_add_distrib, sum_const, Nat.nsmul_eq_mul,
      card_other, ordered S x] at t
    exact t
  have one : ∀ B ∈ S, ∀ D ∈ S.erase B, extra x B D ≤ 1 := by
    intro B hb D hd
    obtain ⟨bc, bx⟩ := mem_through.mp hb
    obtain ⟨ne, ds⟩ := mem_erase.mp hd
    obtain ⟨dc, dx⟩ := mem_through.mp ds
    have sm := h.2 B bc D dc ne.symm
    have e := extra_add bx dx
    omega
  have row : ∀ B ∈ S, visits B ≤ S.card - 1 := by
    intro B hb
    have t := sum_le_sum (one B hb)
    rw [sum_const, Nat.nsmul_eq_mul, Nat.mul_one, card_erase_of_mem hb] at t
    exact t
  have high := sum_le_sum row
  rw [sum_const, Nat.nsmul_eq_mul] at high
  -- At twelve the two sums coincide. Recover equality for each summand twice.
  have bounds := endpoints cap low high
  refine ⟨bounds.1, ?_⟩
  intro full B hb D hd
  have total : (∑ A ∈ S, visits A) = ∑ _ ∈ S, (S.card - 1) := by
    rw [sum_const, Nat.nsmul_eq_mul]
    exact bounds.2 full
  have tight : (∑ E ∈ S.erase B, extra x B E) = ∑ _ ∈ S.erase B, (1 : ℕ) := by
    rw [sum_const, Nat.nsmul_eq_mul, Nat.mul_one, card_erase_of_mem hb]
    exact (sum_eq_sum_iff_of_le row).mp total B hb
  have oneMore := (sum_eq_sum_iff_of_le (one B hb)).mp tight D hd
  have e := extra_add (mem_through.mp hb).2 (mem_through.mp (mem_erase.mp hd).2).2
  rw [oneMore] at e
  exact e.symm

theorem total_degree {C : Family} (h : Packing C) :
    ∑ x : Fin 20, (through C x).card = C.card * 6 := by
  have six : ∀ B ∈ C, ((univ : Row) ∩ B).card = 6 := by
    intro B hb
    rw [univ_inter, h.1 B hb]
  rw [incidences, sum_congr rfl six, sum_const, Nat.nsmul_eq_mul]

/-- A packing of six-sets on twenty labels has at most forty rows. -/
theorem upper {C : Family} (h : Packing C) : C.card ≤ 40 := by
  have cap : ∀ x ∈ (univ : Row), (through C x).card ≤ 12 := fun x _ => (link h x).1
  have t := sum_le_sum cap
  rw [total_degree h, sum_const, Nat.nsmul_eq_mul, card_univ, Fintype.card_fin] at t
  omega

/-- At forty rows, every two distinct rows meet in zero or two points. -/
theorem even_meet {C : Family} (h : Opt C) :
    ∀ B ∈ C, ∀ D ∈ C, B ≠ D → (B ∩ D).card % 2 = 0 := by
  have cap : ∀ x ∈ (univ : Row), (through C x).card ≤ 12 := fun x _ => (link h.2 x).1
  have eq : (∑ x : Fin 20, (through C x).card) = ∑ _ ∈ (univ : Row), (12 : ℕ) := by
    rw [total_degree h.2, h.1, sum_const, Nat.nsmul_eq_mul, card_univ, Fintype.card_fin]
  intro B hb D hd ne
  by_cases pos : 0 < (B ∩ D).card
  · obtain ⟨x, hx⟩ := card_pos.mp pos
    obtain ⟨bx, dx⟩ := mem_inter.mp hx
    have full := (sum_eq_sum_iff_of_le cap).mp eq x (mem_univ x)
    have meet := (link h.2 x).2 full B (mem_through.mpr ⟨hb, bx⟩) D
      (mem_erase.mpr ⟨ne.symm, mem_through.mpr ⟨hd, dx⟩⟩)
    simp only [meet, Nat.mod_self]
  · have z : (B ∩ D).card = 0 := by omega
    simp only [z, Nat.zero_mod]

end Twenty
