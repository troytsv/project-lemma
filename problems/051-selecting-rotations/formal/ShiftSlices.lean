import ShiftSeed

/-! A cover that has a word with just one successful shift can be sampled at
a fixed stride. Each residue class then tests a separate short word. -/
namespace TriplePeriod.RotationCount.Stride

open Module
noncomputable section

variable {n h m c : ℕ}

/-- The coordinate of row r and column t in the original word. -/
def slot (e : n = h * m) (r : Fin h) (t : Fin m) : Fin n :=
  ⟨r.val + h * t.val, by
    have lim : h * (t.val + 1) ≤ h * m := Nat.mul_le_mul_left h t.isLt
    rw [Nat.mul_succ] at lim
    have hr := r.isLt
    omega⟩

theorem rem_slot (e : n = h * m) (r : Fin h) (t : Fin m) :
    (slot e r t).val % h = r.val := by
  change (r.val + h * t.val) % h = r.val
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]

theorem div_slot (e : n = h * m) (r : Fin h) (t : Fin m) :
    (slot e r t).val / h = t.val := by
  change (r.val + h * t.val) / h = t.val
  rw [Nat.add_mul_div_left _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt),
    Nat.div_eq_of_lt r.isLt, Nat.zero_add]

theorem split_slot [NeZero h] (e : n = h * m) (s : Fin n) :
    ∃ r : Fin h, ∃ t : Fin m, s = slot e r t := by
  have ht : s.val / h < m := (Nat.div_lt_iff_lt_mul (NeZero.pos h)).mpr
    (by rw [Nat.mul_comm m h, ← e]; exact s.isLt)
  exact ⟨⟨s.val % h, Nat.mod_lt _ (NeZero.pos h)⟩, ⟨s.val / h, ht⟩,
    Fin.ext (Nat.mod_add_div s.val h).symm⟩

/-- Read a short word without summing or identifying different rows. -/
def row (n m h r : ℕ) : Word n →ₗ[Bit] Word m where
  toFun x j := x ((r : ZMod n) + (h : ZMod n) * (j.val : ZMod n))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def space (n h : ℕ) (V : Submodule Bit (Word m)) : Submodule Bit (Word n) :=
  V.comap (row n m h 0)

private theorem independent [NeZero m] [NeZero h] (e : n = h * m)
    (w : Fin h → Word m) : ∃ x : Word n, ∀ r : Fin h, row n m h r.val x = w r := by
  let base (j : ZMod n) : Fin h := ⟨j.val % h, Nat.mod_lt _ (NeZero.pos h)⟩
  refine ⟨fun j => w (base j) ((j.val / h : ℕ) : ZMod m), ?_⟩
  intro r
  funext i
  let j : ZMod n := (r.val : ZMod n) + (h : ZMod n) * i.val
  have hj : j.val = r.val + h * i.val := by
    dsimp only [j]
    have hi : r.val + h * i.val < n := (slot e r ⟨i.val, ZMod.val_lt i⟩).isLt
    rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast_of_lt hi]
  have hr : base j = r := by
    apply Fin.ext
    change j.val % h = r.val
    rw [hj, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
  change w (base j) ((j.val / h : ℕ) : ZMod m) = w r i
  rw [hr, hj, Nat.add_mul_div_left _ _ (NeZero.pos h), Nat.div_eq_of_lt r.isLt,
    Nat.zero_add, ZMod.natCast_zmod_val]

private theorem read_move [NeZero m] (e : n = h * m) (r : Fin h) (t : Fin m) (x : Word n) :
    row n m h 0 (move (slot e r t).val x) = move t.val (row n m h r.val x) := by
  have red (k : ℕ) : (h : ZMod n) * ((k % m : ℕ) : ZMod n) = (h : ZMod n) * k := by
    have rel := congrArg (fun a : ℕ => (h : ZMod n) * (a : ZMod n)) (Nat.mod_add_div k m)
    change (h : ZMod n) * ((k % m + m * (k / m) : ℕ) : ZMod n) = (h : ZMod n) * k at rel
    rw [Nat.cast_add, Nat.cast_mul, mul_add, ← mul_assoc, ← Nat.cast_mul h m, ← e,
      ZMod.natCast_self, zero_mul, add_zero] at rel
    exact rel
  funext i
  change x (((0 : ℕ) : ZMod n) + (h : ZMod n) * i.val + ((r.val + h * t.val : ℕ) : ZMod n)) =
    x ((r.val : ZMod n) + (h : ZMod n) * (i + (t.val : ZMod m)).val)
  have plus : (i + (t.val : ZMod m)).val = (i.val + t.val) % m := by
    rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val]
  rw [plus, red, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_mul, Nat.cast_add,
    mul_add, add_left_comm]

theorem same_codim [NeZero n] [NeZero h] [NeZero m] (e : n = h * m)
    (V : Submodule Bit (Word m)) (dim : finrank Bit V + c = m) :
    finrank Bit (space n h V) + c = n := by
  classical
  let : Field Bit := Field.ofIsUnitOrEqZero (fun b => by
    rcases bit_cases b with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl isUnit_one)
  have onto : Function.Surjective (row n m h 0) := by
    intro w
    obtain ⟨x, hx⟩ := independent e (fun _ => w)
    exact ⟨x, hx ⟨0, NeZero.pos h⟩⟩
  have sur : Function.Surjective (V.mkQ.comp (row n m h 0)) := V.mkQ_surjective.comp onto
  have rank := (V.mkQ.comp (row n m h 0)).finrank_range_add_finrank_ker
  have dimQ := V.finrank_quotient_add_finrank
  have small : finrank Bit (Word m) = m := (finrank_pi Bit).trans (ZMod.card m)
  have big : finrank Bit (Word n) = n := (finrank_pi Bit).trans (ZMod.card n)
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, LinearMap.ker_comp,
    Submodule.ker_mkQ, big] at rank
  rw [small] at dimQ
  unfold space
  omega

private theorem shift_single [NeZero m] {V : Submodule Bit (Word m)}
    (ess : Essential V) (i : Fin m) :
    ∃ y : Word m, ∀ t : Fin m, move t.val y ∈ V ↔ t = i := by
  obtain ⟨w, k, hw⟩ := ess.2
  let off := (k.val : ZMod m) - (i.val : ZMod m)
  refine ⟨fun j => w (j + off), ?_⟩
  intro t
  let a := (t.val : ZMod m) + off
  let u : Fin m := ⟨a.val, ZMod.val_lt a⟩
  have hu : (u.val : ZMod m) = a := ZMod.natCast_zmod_val a
  have eq : move t.val (fun j : ZMod m => w (j + off)) = move u.val w := by
    funext j
    change w (j + (t.val : ZMod m) + off) = w (j + (u.val : ZMod m))
    rw [add_assoc, hu]
  rw [eq, hw]
  have cast_inj (s t : Fin m) (h : (s.val : ZMod m) = t.val) : s = t := by
    have hv := congrArg (fun z : ZMod m => z.val) h
    rw [ZMod.val_natCast_of_lt s.isLt, ZMod.val_natCast_of_lt t.isLt] at hv
    exact Fin.ext hv
  have hi : (i.val : ZMod m) + off = k.val := by
    dsimp only [off]
    rw [add_comm, sub_add_cancel]
  constructor
  · intro h
    have he : (t.val : ZMod m) + off = (i.val : ZMod m) + off :=
      hu.symm.trans ((congrArg (fun s : Fin m => (s.val : ZMod m)) h).trans hi.symm)
    exact cast_inj t i (add_right_cancel he)
  · intro h
    apply cast_inj u k
    rw [hu]
    change (t.val : ZMod m) + off = k.val
    rw [h, hi]

/-- Every choice of one shift per class is the full list of successful shifts
for a single word. In particular the witnesses for different rows coexist. -/
theorem prescribed_hits [NeZero h] [NeZero m] (e : n = h * m)
    {V : Submodule Bit (Word m)} (ess : Essential V) (pick : Fin h → Fin m) :
    ∃ x : Word n, ∀ (r : Fin h) (t : Fin m),
      move (slot e r t).val x ∈ space n h V ↔ t = pick r := by
  have unitWord (r : Fin h) := shift_single ess (pick r)
  obtain ⟨x, hx⟩ := independent e (fun r => (unitWord r).choose)
  refine ⟨x, ?_⟩
  intro r t
  change row n m h 0 (move (slot e r t).val x) ∈ V ↔ _
  rw [read_move e, hx]
  exact (unitWord r).choose_spec t

/-- Every row has a successful shift, independently of the selected set. -/
theorem row_hit [NeZero m] (e : n = h * m)
    {V : Submodule Bit (Word m)} (cov : Covers V) (x : Word n) (r : Fin h) :
    ∃ t : Fin m, move (slot e r t).val x ∈ space n h V := by
  obtain ⟨s, hs⟩ := cov (row n m h r.val x)
  let i := (s : ZMod m)
  have same : move i.val (row n m h r.val x) = move s (row n m h r.val x) := by
    funext j
    rw [move_at, move_at, ZMod.natCast_zmod_val]
  refine ⟨⟨i.val, ZMod.val_lt i⟩, ?_⟩
  change row n m h 0 (move (slot e r ⟨i.val, ZMod.val_lt i⟩).val x) ∈ V
  rw [read_move e]
  exact same.symm ▸ hs

/-- Exact selected-set criterion with the quantifiers and sign of Selected. -/
theorem test [NeZero h] [NeZero m] (e : n = h * m)
    {V : Submodule Bit (Word m)} (ess : Essential V) (S : Finset (Fin n)) :
    Selected (space n h V) S ↔
      ∃ r : Fin h, ∀ s : Fin n, s.val % h = r.val → s ∈ S := by
  classical
  constructor
  · intro sel
    by_contra miss
    have hole (r : Fin h) : ∃ t : Fin m, slot e r t ∉ S := by
      by_contra no
      apply miss
      refine ⟨r, ?_⟩
      intro s hs
      obtain ⟨a, t, rfl⟩ := split_slot e s
      rw [rem_slot] at hs
      have har : a = r := Fin.ext hs
      subst a
      exact Classical.byContradiction fun ne => no ⟨t, ne⟩
    obtain ⟨x, hx⟩ := prescribed_hits e ess (fun r => (hole r).choose)
    obtain ⟨s, hs, u, hu, agree⟩ := sel x
    have eq : move s.val x = u := by
      funext i
      rw [move_at, agree, add_sub_cancel_right]
    have good : move s.val x ∈ space n h V := eq.symm ▸ hu
    obtain ⟨r, t, rfl⟩ := split_slot e s
    rw [(hx r t).mp good] at hs
    exact (hole r).choose_spec hs
  · rintro ⟨r, all⟩ x
    obtain ⟨t, hit⟩ := row_hit e ess.1 x r
    exact ⟨slot e r t, all _ (rem_slot e r t), move (slot e r t).val x, hit,
      fun i => by rw [move_at, sub_add_cancel]⟩

private def block (e : n = h * m) (r : Fin h) : Fin m ↪ Fin n where
  toFun := slot e r
  inj' := by
    intro a b hab
    apply Fin.ext
    have he := congrArg (fun s : Fin n => s.val / h) hab
    change (slot e r a).val / h = (slot e r b).val / h at he
    rwa [div_slot, div_slot] at he

theorem cost [NeZero h] [NeZero m] (e : n = h * m)
    {V : Submodule Bit (Word m)} (ess : Essential V) :
    (∃ S : Finset (Fin n), Selected (space n h V) S ∧ S.card = m) ∧
      ∀ S : Finset (Fin n), Selected (space n h V) S → m ≤ S.card := by
  have size (r : Fin h) : (Finset.univ.map (block e r)).card = m := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  constructor
  · let r : Fin h := ⟨0, NeZero.pos h⟩
    refine ⟨Finset.univ.map (block e r), (test e ess _).mpr ⟨r, ?_⟩, size r⟩
    intro s hs
    obtain ⟨a, t, rfl⟩ := split_slot e s
    rw [rem_slot] at hs
    have ha : a = r := Fin.ext hs
    subst a
    exact Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩
  · intro S hS
    obtain ⟨r, all⟩ := (test e ess S).mp hS
    rw [← size r]
    apply Finset.card_le_card
    intro s hs
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hs
    exact all _ (rem_slot e r t)

/-- A positive distance from length one is necessary for different rows
to give different translates. The separating word works in the original space. -/
theorem separates [NeZero h] [NeZero m] (e : n = h * m) (hm : 2 ≤ m)
    {V : Submodule Bit (Word m)} (ess : Essential V)
    (a b : Fin n) (ne : a ≠ b) :
    ∃ x : Word n, move a.val x ∈ space n h V ∧ move b.val x ∉ space n h V := by
  classical
  obtain ⟨r, t, rfl⟩ := split_slot e a
  obtain ⟨s, u, rfl⟩ := split_slot e b
  let other : Fin m := if u.val = 0 then ⟨1, hm⟩ else ⟨0, by omega⟩
  have diff : u ≠ other := by
    intro he
    have hv := congrArg (fun j : Fin m => j.val) he
    dsimp only [other] at hv
    split at hv
    · change u.val = 1 at hv
      omega
    · change u.val = 0 at hv
      omega
  let pick := fun j : Fin h => if j = r then t else other
  obtain ⟨x, hx⟩ := prescribed_hits e ess pick
  refine ⟨x, (hx r t).mpr (ite_eq_left rfl).symm, ?_⟩
  intro hb
  have hu := (hx s u).mp hb
  dsimp only [pick] at hu
  by_cases he : s = r
  · rw [ite_eq_left he] at hu
    exact ne (congrArg₂ (slot e) he.symm hu.symm)
  · rw [ite_eq_right he] at hu
    exact diff hu

open scoped Classical

def complete (h : ℕ) (S : Finset (Fin n)) : Finset (Fin h) :=
  Finset.univ.filter (fun r => ∀ s : Fin n, s.val % h = r.val → s ∈ S)

def hits (U : Submodule Bit (Word n)) (S : Finset (Fin n)) (x : Word n) : Finset (Fin n) :=
  S.filter (fun s => move s.val x ∈ U)

/-- The exact worst case is one success per complete residue class. -/
theorem worst [NeZero h] [NeZero m] (e : n = h * m)
    {V : Submodule Bit (Word m)} (ess : Essential V) (S : Finset (Fin n)) :
    (∀ x, (complete h S).card ≤ (hits (space n h V) S x).card) ∧
    ∃ x, (hits (space n h V) S x).card = (complete h S).card := by
  let emb (p : Fin h → Fin m) : Fin h ↪ Fin n := {
    toFun := fun r => slot e r (p r)
    inj' := by
      intro r t eq
      have same : (slot e r (p r)).val % h = (slot e t (p t)).val % h :=
        congrArg (fun s : Fin n => s.val % h) eq
      rw [rem_slot, rem_slot] at same
      exact Fin.ext same }
  have lo (x : Word n) : (complete h S).card ≤ (hits (space n h V) S x).card := by
    let p (r : Fin h) := (row_hit e ess.1 x r).choose
    rw [← Finset.card_map (emb p)]
    apply Finset.card_le_card
    intro s hs
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hs
    have all := (Finset.mem_filter.mp hr).2
    exact Finset.mem_filter.mpr ⟨all _ (rem_slot e r (p r)), (row_hit e ess.1 x r).choose_spec⟩
  let p (r : Fin h) : Fin m :=
    if hmiss : ∃ t, slot e r t ∉ S then hmiss.choose else ⟨0, NeZero.pos m⟩
  have whole (r : Fin h) (mem : slot e r (p r) ∈ S) : r ∈ complete h S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
    intro s hs
    obtain ⟨a, t, rfl⟩ := split_slot e s
    rw [rem_slot] at hs
    have ar : a = r := Fin.ext hs
    subst a
    by_contra missing
    have miss : ∃ j, slot e r j ∉ S := ⟨t, missing⟩
    have bad : slot e r (p r) ∉ S := by
      dsimp only [p]
      rw [dite_eq_left miss]
      exact miss.choose_spec
    exact bad mem
  obtain ⟨x, hx⟩ := prescribed_hits e ess p
  refine ⟨lo, x, Nat.le_antisymm ?_ (lo x)⟩
  rw [← Finset.card_map (emb p)]
  apply Finset.card_le_card
  intro s hs
  obtain ⟨r, t, rfl⟩ := split_slot e s
  obtain ⟨hs, hit⟩ := Finset.mem_filter.mp hs
  have eq := (hx r t).mp hit
  subst t
  exact Finset.mem_map.mpr ⟨r, whole r hs, rfl⟩

/-- Consequences expressed on one and the same original space. -/
def Profile (U : Submodule Bit (Word n)) (c h m : ℕ) : Prop :=
  finrank Bit U + c = n ∧
  (∀ S : Finset (Fin n), Selected U S ↔
    ∃ r : Fin h, ∀ s : Fin n, s.val % h = r.val → s ∈ S) ∧
  (∃ S : Finset (Fin n), Selected U S ∧ S.card = m) ∧
  (∀ S : Finset (Fin n), Selected U S → m ≤ S.card) ∧
  (∀ a b : Fin n, a ≠ b → ∃ x : Word n, move a.val x ∈ U ∧ move b.val x ∉ U) ∧
  ∀ S : Finset (Fin n), (∀ x, (complete h S).card ≤ (hits U S x).card) ∧
    ∃ x, (hits U S x).card = (complete h S).card

theorem realize [NeZero n] [NeZero h] [NeZero m] (e : n = h * m)
    (hm : 2 ≤ m) {V : Submodule Bit (Word m)}
    (ess : Essential V) (dim : finrank Bit V + c = m) :
    Profile (space n h V) c h m :=
  ⟨same_codim e V dim, test e ess, (cost e ess).1, (cost e ess).2, separates e hm ess,
    worst e ess⟩

end
end TriplePeriod.RotationCount.Stride
