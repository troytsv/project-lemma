import TripleCollision

/-! Counting successful positions in each of the three residue classes. -/
namespace TriplePeriod.Faults

open Module

variable {n M c b i h : ℕ} {U : Submodule Bit (Word n)}

/-- After fewer than h erasures a single remaining shift must work on the whole word. -/
def Safe (U : Submodule Bit (Word n)) (S : Finset (Fin n)) (h : ℕ) : Prop :=
  ∀ E : Finset (Fin n), E.card < h → ∀ x : Word n,
    ∃ s ∈ S, s ∉ E ∧ ∃ u ∈ U, ∀ i, x i = u (i - (s.val : ZMod n))

theorem enough (S : Finset (Fin n)) :
    Safe U S h ↔ ∀ x : Word n, ∃ f : Fin h ↪ ↥S,
      ∀ j, move (f j).val.val x ∈ U := by
  classical
  constructor
  · intro ok x
    let G := S.filter (fun s => move s.val x ∈ U)
    have bound : h ≤ G.card := by
      by_contra! bad
      obtain ⟨s, hs, miss, u, hu, eq⟩ := ok G bad x
      have he : move s.val x = u := by
        funext j
        rw [move_at, eq, add_sub_cancel_right]
      exact miss (Finset.mem_filter.mpr ⟨hs, he.symm ▸ hu⟩)
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin h) ≤ Fintype.card G by
        rw [Fintype.card_fin, Fintype.card_coe]; exact bound)
    let g : Fin h ↪ ↥S :=
      ⟨fun j => ⟨(f j).val, (Finset.mem_filter.mp (f j).property).1⟩,
        fun _ _ e => f.injective (Subtype.ext (congrArg (fun t : ↥S => t.val) e))⟩
    exact ⟨g, fun j => (Finset.mem_filter.mp (f j).property).2⟩
  · intro ok E he x
    obtain ⟨f, good⟩ := ok x
    have ex : ∃ j, (f j).val ∉ E := by
      by_contra! bad
      let g : Fin h ↪ ↥E := ⟨fun j => ⟨(f j).val, bad j⟩,
        fun _ _ e => f.injective (Subtype.ext (congrArg (fun t : ↥E => t.val) e))⟩
      have le := Fintype.card_le_of_embedding g
      rw [Fintype.card_fin, Fintype.card_coe] at le
      exact (Nat.not_lt.mpr le) he
    obtain ⟨j, hj⟩ := ex
    refine ⟨_, (f j).property, hj, _, good j, ?_⟩
    intro i
    rw [move_at, sub_add_cancel]

private theorem move_injective (s : ℕ) : Function.Injective (move (n := n) s) := by
  intro x y h
  funext j
  simpa only [move_at, sub_add_cancel] using congrFun h (j - (s : ZMod n))

private theorem stable (s : ℕ) (x : Word n)
    (hx : x ∈ LinearMap.range (D n ^ b)) : move s x ∈ LinearMap.range (D n ^ b) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨move s y, D_move s b y⟩

variable [NeZero n]

private theorem find_nonzero (p : Period n M) (cov : Covers U)
    (hc : 0 < c) (dim : finrank Bit U + c = n) :
    ∃ k t : ℕ, ∃ g ∈ U.dualAnnihilator, Head g k t := by
  classical
  let : Field Bit := Field.ofIsUnitOrEqZero (fun t => by
    rcases bit_cases t with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl isUnit_one)
  have amb : finrank Bit (Word n) = n := (finrank_pi Bit).trans (ZMod.card n)
  have sum := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  rw [amb] at sum
  have pos : 0 < finrank Bit U.dualAnnihilator :=
    lt_of_lt_of_eq hc (Nat.add_left_cancel (dim.trans sum.symm))
  have hbot : U.dualAnnihilator ≠ ⊥ := by
    intro bad
    rw [bad, finrank_bot] at pos
    exact (Nat.lt_irrefl _ pos)
  obtain ⟨f, hf, nf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨r, j, _, h⟩ := findHead p cov hf nf
  exact ⟨r, j, f, hf, h⟩

private theorem least_head (p : Period n M) (cov : Covers U)
    (hc : 0 < c) (dim : finrank Bit U + c = n) :
    ∃ b i : ℕ, ∃ g ∈ U.dualAnnihilator, Head g b i ∧
      ∀ f ∈ U.dualAnnihilator, ∀ r j, Head f r j → b ≤ r := by
  classical
  obtain ⟨r, j, f, hf, h⟩ := find_nonzero p cov hc dim
  let occupied (k : ℕ) := ∃ t : ℕ, ∃ g ∈ U.dualAnnihilator, Head g k t
  have ex : ∃ k, occupied k := ⟨r, j, f, hf, h⟩
  obtain ⟨t, g, hg, head⟩ := Nat.find_spec ex
  exact ⟨Nat.find ex, t, g, hg, head,
    fun w hw k l hl => Nat.find_min' ex (m := k) ⟨l, w, hw, hl⟩⟩

private theorem dimension_budget {u v w z l n c : ℕ}
    (hs : w + z = n) (hd : u + c = n) (he : w + l = u + v) (hz : z ≤ 1) (hc : 0 < c) :
    l + (c-1) ≤ v := by omega

/-- At the first occupied level just one independent check vanishes
on the entire next image. Evaluation on a single probe detects it. -/
private theorem restricted (p : Period n M) (cov : Covers U) (hc : 0 < c)
    (dim : finrank Bit U + c = n)
    {g : Check n} (hg : g ∈ U.dualAnnihilator) (head : Head g b i)
    (minimal : ∀ f ∈ U.dualAnnihilator, ∀ r j, Head f r j → b ≤ r) :
    finrank Bit ↥(U ⊓ LinearMap.range (D n ^ (b+1))) + (c-1) ≤
      finrank Bit (LinearMap.range (D n ^ (b+1))) := by
  classical
  let : Field Bit := Field.ofIsUnitOrEqZero (fun t => by
    rcases bit_cases t with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl isUnit_one)
  let K := LinearMap.range (D n ^ (b+1))
  let W := U.dualAnnihilator ⊓ K.dualAnnihilator
  let ev : W →ₗ[Bit] Bit := {
    toFun := fun f => f.val (probe n b (i+1))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have trivialKer : ∀ f : W, ev f = 0 → f = 0 := by
    intro f e
    by_contra ne
    have nf : f.val ≠ 0 := fun eq => ne (Subtype.ext eq)
    obtain ⟨r, j, _, h⟩ := findHead p cov f.property.1 nf
    have hi : r ≤ b := by
      by_contra bad
      have gt : b < r := Nat.lt_of_not_ge bad
      have mem : probe n r (j+1) ∈ K := by
        refine ⟨(D n ^ (r - (b+1))) (move (j+1) (spike n 0)), ?_⟩
        rw [D_join, Nat.add_sub_of_le (show b+1 ≤ r from gt), probe]
      have z := (Submodule.mem_dualAnnihilator f.val).mp f.property.2 _ mem
      exact one_ne_zero (h.one.symm.trans z)
    have eq := Nat.le_antisymm hi (minimal f.val f.property.1 r j h)
    subst r
    have phase : j = i := same_phase cov f.property.1 hg h head
    subst j
    exact one_ne_zero (h.one.symm.trans e)
  have inj : Function.Injective ev := by
    intro f h eq
    exact sub_eq_zero.mp (trivialKer (f - h) (sub_eq_zero.mpr eq))
  have small : finrank Bit W ≤ 1 := by
    have h := LinearMap.finrank_le_finrank_of_injective inj
    rw [CommSemiring.finrank_self] at h
    exact h
  have amb : finrank Bit (Word n) = n := (finrank_pi Bit).trans (ZMod.card n)
  have sum := Subspace.finrank_add_finrank_dualAnnihilator_eq (U ⊔ K)
  rw [Submodule.dualAnnihilator_sup_eq, amb] at sum
  change finrank Bit ↥(U ⊔ K) + finrank Bit W = n at sum
  have eq := Submodule.finrank_sup_add_finrank_inf_eq U K
  change finrank Bit ↥(U ⊓ K) + (c-1) ≤ finrank Bit K
  exact dimension_budget sum dim eq small hc

/-- Count h successes for each point in a translate of K. For each shift,
subtract the image of a single fixed point served by that shift. -/
private theorem slice (K : Submodule Bit (Word n)) (x : Word n) (S : Finset (Fin n))
    (keep : ∀ s : ℕ, ∀ v ∈ K, move s v ∈ K)
    (hit : ∀ v : K, ∃ f : Fin h ↪ ↥S, ∀ j, move (f j).val.val (x + v.val) ∈ U) :
    h * 2 ^ finrank Bit K ≤ S.card * 2 ^ finrank Bit ↥(U ⊓ K) := by
  classical
  let : Field Bit := Field.ofIsUnitOrEqZero (fun t => by
    rcases bit_cases t with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl isUnit_one)
  let σ (z : Fin h × K) : ↥S := (hit z.2).choose z.1
  let y (z : Fin h × K) := move (σ z).val.val (x + z.2.val)
  have good (z : Fin h × K) : y z ∈ U := (hit z.2).choose_spec z.1
  let base (s : ↥S) : Word n := if e : ∃ z, σ z = s then y e.choose else 0
  have diff (v : Fin h × K) : y v - base (σ v) ∈ U ⊓ K := by
    have e : ∃ w, σ w = σ v := ⟨v, rfl⟩
    dsimp only [base]
    rw [dite_eq_left e]
    refine ⟨U.sub_mem (good v) (good _), ?_⟩
    dsimp only [y]
    rw [e.choose_spec, ← map_sub, add_sub_add_left_eq_sub]
    exact keep _ _ (K.sub_mem v.2.property e.choose.2.property)
  let encode (v : Fin h × K) : ↥S × ↥(U ⊓ K) := (σ v, ⟨_, diff v⟩)
  have inj : Function.Injective encode := by
    rintro ⟨i,u⟩ ⟨j,v⟩ eq
    have he : σ (i,u) = σ (j,v) := congrArg Prod.fst eq
    have hd : y (i,u) - base (σ (i,u)) = y (j,v) - base (σ (j,v)) :=
      congrArg (fun q : ↥S × ↥(U ⊓ K) => q.2.val) eq
    rw [he, sub_eq_add_neg, sub_eq_add_neg] at hd
    have hy := add_right_cancel hd
    dsimp only [y] at hy
    rw [he] at hy
    have hv : u = v := Subtype.ext (add_left_cancel (move_injective _ hy))
    subst v
    exact Prod.ext ((hit u).choose.injective he) rfl
  have bits (L : Submodule Bit (Word n)) : Fintype.card L = 2 ^ finrank Bit L :=
    (Module.card_fintype (Module.finBasis Bit L)).trans
      (congrArg₂ (fun q k : ℕ => q ^ k) (ZMod.card 2) (Fintype.card_fin _))
  have bound := Fintype.card_le_of_injective encode inj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, bits K, bits (U ⊓ K)] at bound
  exact bound

theorem per_phase (p : Period n M) (S : Finset (Fin n)) (ok : Safe U S h)
    (hh : 0 < h) (hc : 0 < c) (dim : finrank Bit U + c = n) (r : ℕ) (hr : r < 3) :
    h * 2 ^ (c-1) ≤ (S.filter (fun s => s.val % 3 = r)).card := by
  classical
  have cov : Covers U := by
    intro x
    obtain ⟨f, good⟩ := (enough S).mp ok x
    exact ⟨_, good ⟨0, hh⟩⟩
  obtain ⟨k, j, g, hg, head, minimal⟩ := least_head p cov hc dim
  let K := LinearMap.range (D n ^ (k+1))
  let x := probe n k (j + (3-r))
  let A := S.filter (fun s => s.val % 3 = r)
  have hits : ∀ v : K, ∃ f : Fin h ↪ ↥A, ∀ i, move (f i).val.val (x + v.val) ∈ U := by
    intro v
    obtain ⟨f, good⟩ := (enough S).mp ok (x + v.val)
    have force (s : Fin n) (hs : s ∈ S) (hit : move s.val (x + v.val) ∈ U) : s ∈ A := by
      have check := (Submodule.mem_dualAnnihilator g).mp hg _ hit
      have zero : g (move s.val v.val) = 0 := by
        obtain ⟨y, hy⟩ := stable (b := k+1) s.val v.val v.property
        rw [← hy]
        exact head.gone _ (Nat.lt_succ_self k) y
      rw [map_add, map_add, zero, add_zero] at check
      change g (move s.val (probe n k (j + (3-r)))) = 0 at check
      rw [← probe_add, head.zero] at check
      have hj := head.small
      exact Finset.mem_filter.mpr ⟨hs, by omega⟩
    exact ⟨⟨fun i => ⟨_, force _ (f i).property (good i)⟩,
      fun _ _ eq => f.injective (Subtype.ext (congrArg (fun t : ↥A => t.val) eq))⟩, good⟩
  have hi := slice (U := U) K x A (stable (b := k+1)) hits
  have lo : finrank Bit ↥(U ⊓ K) + (c-1) ≤ finrank Bit K :=
    restricted p cov hc dim hg head minimal
  have mul : h * 2 ^ (c-1) * 2 ^ finrank Bit ↥(U ⊓ K) ≤ A.card * 2 ^ finrank Bit ↥(U ⊓ K) := by
    rw [Nat.mul_assoc, ← pow_add, Nat.add_comm (c-1)]
    exact (Nat.mul_le_mul_left h (Nat.pow_le_pow_right (by decide : 0 < 2) lo)).trans hi
  exact Nat.le_of_mul_le_mul_right mul (Nat.pow_pos (by decide))

theorem total (p : Period n M) (S : Finset (Fin n)) (ok : Safe U S h)
    (hh : 0 < h) (hc : 0 < c) (dim : finrank Bit U + c = n) :
    h * (3 * 2 ^ (c-1)) ≤ S.card := by
  calc
    h * (3 * 2 ^ (c-1)) = ∑ _r ∈ Finset.range 3, h * 2 ^ (c-1) := by
      simp [Nat.mul_left_comm]
    _ ≤ ∑ r ∈ Finset.range 3, (S.filter (fun s => s.val % 3 = r)).card :=
      Finset.sum_le_sum (fun r hr => per_phase p S ok hh hc dim r (Finset.mem_range.mp hr))
    _ = S.card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter S (Finset.range 3) (fun s => s.val % 3)]
      exact congrArg Finset.card (Finset.filter_true_of_mem (fun _ _ =>
        Finset.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 3))))

end TriplePeriod.Faults
