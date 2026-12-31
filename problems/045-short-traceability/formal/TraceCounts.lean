import TraceWords

/- Exact sizes from the two local tracing theorems. Only the upper bounds
   need the shape hypotheses under repetition. The lower constructions
   concern actual lists of distinct words, including small alphabets. -/
namespace ShortTrace.Counts
set_option autoImplicit false

variable {n q d : Nat} {C : Code n q}

private theorem rows_nodup {m : Nat} {α : Type} {f : Fin m → α}
    (inj : ∀ u v, f u = f v → u = v) : (List.ofFn f).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj e
  rw [List.getElem_ofFn hi, List.getElem_ofFn hj] at e
  exact congrArg Fin.val (inj _ _ e)

private theorem positions (n : Nat) : (List.finRange n).Nodup :=
  rows_nodup (f := fun i : Fin n => i) (fun _ _ h => h)

private theorem alphabet {L : List (Fin q)} (nd : L.Nodup) : L.length ≤ q := by
  have sub : L ⊆ List.finRange q := fun _ _ => List.mem_finRange _
  simpa only [List.length_finRange] using nd.length_le_of_subset sub

/-- In one column the unmarked rows have distinct letters. -/
private theorem distinct {U : Code n q} (i : Fin n) (nd : U.Nodup) (sub : U ⊆ C)
    (un : ∀ x ∈ U, ¬ Mark C x i) : (U.map fun x => x i).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp nd)
  intro x y hx hy ne e
  exact un x hx ⟨y, sub hy, Ne.symm ne, e.symm⟩

theorem repeated_of_long (nd : C.Nodup) (long : q < C.length) : Repeated C := by
  intro i
  apply Classical.byContradiction
  intro missing
  have un : ∀ x ∈ C, ¬ Mark C x i := fun x hx h => missing ⟨x, hx, h⟩
  have h := alphabet (distinct i nd (List.Subset.refl C) un)
  rw [List.length_map] at h
  exact Nat.not_lt_of_ge h long

private noncomputable def flag (C : Code n q) (i : Fin n) (x : Word n q) : Bool :=
  @decide (Mark C x i) (Classical.propDecidable _)

private noncomputable def marked (C : Code n q) (i : Fin n) : Code n q :=
  C.filter (flag C i)

private theorem mem_marked {x : Word n q} {i : Fin n} :
    x ∈ marked C i ↔ x ∈ C ∧ Mark C x i := by
  simp [marked, flag]

private theorem split_length {α : Type} (p : α → Bool) (L : List α) :
    (L.filter p).length + (L.filter fun x => !(p x)).length = L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases h : p x <;> simp [h] <;> omega

/-- One repeated letter is unavailable to all unmarked rows. -/
private theorem many_marks (nd : C.Nodup) (rep : Repeated C) (i : Fin n) :
    C.length - (q - 1) ≤ (marked C i).length := by
  let U := C.filter fun x => !(flag C i x)
  have un : ∀ x ∈ U, x ∈ C ∧ ¬ Mark C x i := by
    intro x hx
    simpa [U, flag] using hx
  have du : U.Nodup := List.Nodup.sublist List.filter_sublist nd
  have dm := distinct (C := C) i du (fun x hx => (un x hx).1) (fun x hx => (un x hx).2)
  obtain ⟨x, hx, hm⟩ := rep i
  have absent : x i ∉ U.map (fun y => y i) := by
    intro mem
    obtain ⟨y, hy, e⟩ := List.mem_map.mp mem
    by_cases eq : x = y
    · subst y
      exact (un x hy).2 hm
    · exact (un y hy).2 ⟨x, hx, eq, e.symm⟩
  have le := alphabet (List.nodup_cons.mpr ⟨absent, dm⟩)
  rw [List.length_cons, List.length_map] at le
  have total : (marked C i).length + U.length = C.length := split_length (flag C i) C
  omega

/-- Count on any d + 1 columns with pairwise disjoint marked populations. -/
theorem count (nd : C.Nodup) (hd : 0 < d) (J : List (Fin n))
    (nj : J.Nodup) (size : J.length = d + 1)
    (sep : ∀ x ∈ C, ∀ i ∈ J, ∀ j ∈ J, Mark C x i → Mark C x j → i = j) :
    C.length ≤ bound d q := by
  by_cases small : C.length ≤ q
  · exact Nat.le_trans small (Nat.le_max_left _ _)
  have rep := repeated_of_long nd (Nat.lt_of_not_ge small)
  have allnd : (J.flatMap (marked C)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    refine ⟨fun i _ => List.Pairwise.filter (flag C i) (List.nodup_iff_pairwise_ne.mp nd),
      List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp nj)⟩
    intro i j hi hj ne x hx y hy eq
    subst y
    obtain ⟨hc, hmi⟩ := mem_marked.mp hx
    exact ne (sep x hc i hi j hj hmi (mem_marked.mp hy).2)
  have sub : J.flatMap (marked C) ⊆ C := by
    intro x hx
    obtain ⟨i, _, h⟩ := List.mem_flatMap.mp hx
    exact (mem_marked.mp h).1
  have mass (L : List (Fin n)) :
      L.length * (C.length - (q - 1)) ≤ (L.flatMap (marked C)).length := by
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.length_cons, List.flatMap_cons, List.length_append, Nat.add_mul, Nat.one_mul]
      have lower := many_marks nd rep i
      omega
  have h := Nat.le_trans (mass J) (allnd.length_le_of_subset sub)
  rw [size, Nat.add_mul, Nat.one_mul] at h
  have quotient : C.length - (q - 1) ≤ (q - 1) / d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.mul_comm]
    omega
  exact Nat.le_trans (by omega : C.length ≤ (q - 1) + (q - 1) / d) (Nat.le_max_right _ _)

private theorem count_all {B : Code (d + 1) q} (nd : B.Nodup) (hd : 0 < d)
    (s : Single B) : B.length ≤ bound d q :=
  count nd hd _ (positions _) List.length_finRange (fun x hx i _ j _ => s x hx i j)

private theorem count_off {B : Code (d + 2) q} (nd : B.Nodup) (hd : 0 < d)
    (a : Fin (d + 2)) (s : SingleOff B a) : B.length ≤ bound d q := by
  have allnd := positions (d + 2)
  apply count nd hd ((List.finRange (d + 2)).erase a) (List.Nodup.erase a allnd)
  · have size := List.length_erase_of_mem (List.mem_finRange a)
    rw [List.length_finRange] at size
    omega
  · intro x hx i hi j hj
    exact s x hx i j (allnd.mem_erase_iff.mp hi).1 (allnd.mem_erase_iff.mp hj).1

/- Rows are indexed from zero. In column i a single interval of k rows
   shares zero. Its complement uses the positive letters in order.
   This is the grouped construction of Owen and Ng, Example 3.1. -/
private def letter (s k u : Nat) : Nat :=
  if u < s then u + 1 else if u < s + k then 0 else u + 1 - k

private theorem letter_bound {s k u : Nat} (hq : 0 < q) (hs : s ≤ q - 1)
    (hu : u < q - 1 + k) : letter s k u < q := by
  unfold letter
  repeat' split
  all_goals omega

private theorem occupied {s k u v : Nat} (ne : v ≠ u)
    (eq : letter s k v = letter s k u) : s ≤ u ∧ u < s + k := by
  unfold letter at eq
  repeat' split at eq
  all_goals omega

private theorem unique_column {k u : Nat} {i j : Fin n}
    (hi : i.val * k ≤ u ∧ u < i.val * k + k)
    (hj : j.val * k ≤ u ∧ u < j.val * k + k) : i = j := by
  have before (a b : Nat) (h : a < b) : a * k + k ≤ b * k := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right k h
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · have h := before _ _ lt
    omega
  · exact eq
  · have h := before _ _ gt
    omega

private def grouped {k : Nat} (hq : 0 < q) (space : d * k ≤ q - 1)
    (u : Fin (q - 1 + k)) : Word (d + 1) q := fun i =>
  ⟨letter (i.val * k) k u.val,
    letter_bound hq (Nat.le_trans (Nat.mul_le_mul_right k (Nat.le_of_lt_succ i.isLt))
      space) u.isLt⟩

private theorem shared {k : Nat} (hq : 0 < q) (space : d * k ≤ q - 1)
    {u v : Fin (q - 1 + k)} {i : Fin (d + 1)} (ne : v ≠ u)
    (eq : grouped hq space v i = grouped hq space u i) :
    i.val * k ≤ u.val ∧ u.val < i.val * k + k :=
  occupied (Fin.val_ne_iff.mpr ne) (congrArg Fin.val eq)

private theorem grouped_spec {k : Nat} (hd : 0 < d) (hq : 0 < q)
    (space : d * k ≤ q - 1) :
    (List.ofFn (grouped hq space)).Nodup ∧ Single (List.ofFn (grouped hq space)) := by
  constructor
  · apply rows_nodup
    intro u v eq
    by_cases e : u = v
    · exact e
    · let posA : Fin (d + 1) := ⟨0, by omega⟩
      let posB : Fin (d + 1) := ⟨1, by omega⟩
      have p := shared hq space (i := posA) e (congrFun eq posA)
      have r := shared hq space (i := posB) e (congrFun eq posB)
      have bad : (0 : Nat) = 1 := congrArg Fin.val (unique_column (i := posA) (j := posB) p r)
      exact False.elim (Nat.zero_ne_one bad)
  · intro x hx i j mi mj
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨y, hy, ny, ey⟩ := mi
    obtain ⟨z, hz, nz, ez⟩ := mj
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hy
    obtain ⟨w, rfl⟩ := List.mem_ofFn.mp hz
    have nv : v ≠ u := fun e => ny (congrArg (grouped hq space) e)
    have nw : w ≠ u := fun e => nz (congrArg (grouped hq space) e)
    exact unique_column (shared hq space (i := i) nv ey) (shared hq space (i := j) nw ez)

private theorem no_constant_of_long (hn : 2 ≤ n) (nd : C.Nodup) (long : q < C.length)
    (single : Single C) : NoConstant C := by
  intro i constant
  have other : ∃ j : Fin n, j ≠ i := by
    by_cases e : i.val = 0
    · exact ⟨⟨1, by omega⟩, Fin.val_ne_iff.mp (by change 1 ≠ i.val; omega)⟩
    · exact ⟨⟨0, by omega⟩, Fin.val_ne_iff.mp (Ne.symm e)⟩
  obtain ⟨j, diff⟩ := other
  obtain ⟨x, hx, y, hy, ne, eq⟩ := repeated_of_long nd long j
  exact diff (single x hx j i ⟨y, hy, ne, eq⟩ ⟨y, hy, ne, constant y hy x hx⟩)

/-- A size witness independent of either tracing theorem. At small q use
    the q constant words, so distinct rows disagree everywhere. -/
theorem attain (d q : Nat) (hd : 0 < d) (hq : 0 < q) :
    ∃ B : Code (d + 1) q, B.Nodup ∧ Single B ∧
      (2 ≤ q → NoConstant B) ∧ B.length = bound d q := by
  by_cases small : bound d q ≤ q
  · let f : Fin q → Word (d + 1) q := fun u _ => u
    refine ⟨List.ofFn f, rows_nodup ?_, ?_, ?_, ?_⟩
    · intro u v e
      exact congrFun e 0
    · intro x hx i _ mi _
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hx
      obtain ⟨y, hy, ne, e⟩ := mi
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hy
      exact False.elim (ne (congrArg f (show v = u from e)))
    · intro large i constant
      let u : Fin q := ⟨0, hq⟩
      let v : Fin q := ⟨1, by omega⟩
      have e : u = v := constant (f u) (List.mem_ofFn.mpr ⟨u, rfl⟩)
        (f v) (List.mem_ofFn.mpr ⟨v, rfl⟩)
      exact Nat.zero_ne_one (congrArg Fin.val e)
    · rw [List.length_ofFn]
      exact Nat.le_antisymm (Nat.le_max_left _ _) small
  · have space := Nat.mul_div_le (q - 1) d
    obtain ⟨nd, single⟩ := grouped_spec hd hq space
    have le : q ≤ q - 1 + (q - 1) / d := by
      apply Nat.le_of_not_gt
      intro h
      exact small (Nat.max_le_of_le_of_le (Nat.le_refl q) (Nat.le_of_lt h))
    have len : (List.ofFn (grouped hq space)).length = bound d q := by
      rw [List.length_ofFn, bound, Nat.max_eq_right le]
    have long : q < (List.ofFn (grouped hq space)).length := by omega
    exact ⟨_, nd, single, fun _ => no_constant_of_long (by omega) nd long single, len⟩

/- Add a constant first column. Read the old coordinates at successors,
   retaining the original row identities. -/
private def pad (hq : 0 < q) (x : Word n q) : Word (n + 1) q :=
  fun i => Fin.cases (motive := fun _ => Fin q) ⟨0, hq⟩ x i

private theorem unpad_mark (hq : 0 < q) {x : Word n q} {i : Fin n}
    (h : Mark (C.map (pad hq)) (pad hq x) i.succ) : Mark C x i := by
  obtain ⟨y, hy, ne, e⟩ := h
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  exact ⟨z, hz, fun eq => ne (congrArg (pad hq) eq), e⟩

private theorem padded (hq : 0 < q) (nd : C.Nodup) (s : Single C) :
    (C.map (pad hq)).Nodup ∧ ConstantAt (C.map (pad hq)) 0 ∧
      SingleOff (C.map (pad hq)) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp nd)
    intro x y _ _ ne eq
    apply ne
    funext i
    exact congrFun eq i.succ
  · intro x hx y hy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    rfl
  · intro x hx i j ni nj mi mj
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    have pred (a : Fin (n + 1)) (ha : a ≠ 0) : ∃ b : Fin n, b.succ = a := by
      cases a using Fin.cases with
      | zero => exact False.elim (ha rfl)
      | succ b => exact ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := pred i ni
    obtain ⟨b, rfl⟩ := pred j nj
    exact congrArg Fin.succ (s u hu a b (unpad_mark hq mi) (unpad_mark hq mj))

/-- The broad sufficiency hypotheses here and below have no Repeated premise. -/
theorem firstMaximum (shape : FirstShape)
    (suff : ∀ (t q : Nat), 2 ≤ t → 0 < q → ∀ B : Code (t + 1) q,
      B.Nodup → Single B → Traces B t) : FirstMaximum := by
  intro t q ht hq
  constructor
  · intro B nd tr _
    by_cases small : B.length ≤ q
    · exact Nat.le_trans small (Nat.le_max_left _ _)
    have rep := repeated_of_long nd (Nat.lt_of_not_ge small)
    exact count_all nd (by omega) ((shape t q ht hq B nd rep).mp tr)
  · obtain ⟨B, nd, s, _, len⟩ := attain t q (by omega) hq
    exact ⟨B, nd, suff t q ht hq B nd s, True.intro, len⟩

theorem secondMaximum (shape : SecondShape)
    (suff : ∀ (t q : Nat), 3 ≤ t → 0 < q → ∀ B : Code (t + 2) q,
      B.Nodup → (Single B ∨ ∃ a, ConstantAt B a ∧ SingleOff B a) → Traces B t) :
    SecondMaximum := by
  intro t q ht hq
  constructor
  · intro B nd tr _
    by_cases small : B.length ≤ q
    · exact Nat.le_trans small (Nat.le_max_left _ _)
    have rep := repeated_of_long nd (Nat.lt_of_not_ge small)
    rcases (shape t q ht hq B nd rep).mp tr with single | ⟨a, _, s⟩
    · exact count_off nd (by omega) 0 (fun x hx i j _ _ => single x hx i j)
    · exact count_off nd (by omega) a s
  · obtain ⟨B, nd, s, _, len⟩ := attain t q (by omega) hq
    obtain ⟨dn, c, off⟩ := padded hq nd s
    exact ⟨B.map (pad hq), dn, suff t q ht hq _ dn (.inr ⟨0, c, off⟩),
      True.intro, Eq.trans (List.length_map (pad hq)) len⟩

theorem noConstantMaximum (shape : SecondShape)
    (suff : ∀ (t q : Nat), 3 ≤ t → 0 < q → ∀ B : Code (t + 2) q,
      B.Nodup → (Single B ∨ ∃ a, ConstantAt B a ∧ SingleOff B a) → Traces B t) :
    NoConstantMaximum := by
  intro t q ht hq
  have pos : 0 < q := by omega
  constructor
  · intro B nd tr nc
    by_cases small : B.length ≤ q
    · exact Nat.le_trans small (Nat.le_max_left _ _)
    have rep := repeated_of_long nd (Nat.lt_of_not_ge small)
    rcases (shape t q ht pos B nd rep).mp tr with single | ⟨a, c, _⟩
    · exact count_all (d := t + 1) nd (by omega) single
    · exact False.elim (nc a c)
  · obtain ⟨B, nd, s, nc, len⟩ := attain (t + 1) q (by omega) pos
    exact ⟨B, nd, suff t q ht pos B nd (.inl s), nc hq, len⟩

namespace Literal

/- Every row in the eight-word example shares one letter. Changing the
   first letter of the third row creates a tie against three suppliers. -/
private def row (a b c d : Fin 7) : Word 4 7 := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def sample (a : Fin 7) : Code 4 7 :=
  [row 0 1 1 1, row 0 2 2 2, row a 0 3 3, row 2 0 4 4,
   row 3 3 0 5, row 4 4 0 6, row 5 5 5 0, row 6 6 6 0]

private def suppliers : Code 4 7 := [row 0 1 1 1, row 2 0 4 4, row 4 4 0 6]
private def child := row 0 0 0 6

local instance : DecidableEq (Word 4 7) := fun x y =>
  decidable_of_iff (∀ i, x i = y i) ⟨fun h => funext h, fun h i => congrFun h i⟩

theorem indices : bound 3 1 = 1 ∧ bound 3 6 = 6 ∧ bound 3 7 = 8 ∧ bound 4 7 = 7 := by
  decide +kernel

theorem sharp (shape : FirstShape) :
    (sample 1).Nodup ∧ Traces (sample 1) 3 ∧ (sample 1).length = bound 3 7 := by
  have eq : @Eq (Code 4 7)
      (List.ofFn (grouped (q := 7) (d := 3) (k := 2) (by decide) (by decide)))
      (sample 1) := by decide +kernel
  have spec := grouped_spec (q := 7) (d := 3) (k := 2) (by decide) (by decide) (by decide)
  rw [eq] at spec
  have rep := repeated_of_long spec.1 (by decide)
  exact ⟨spec.1, (shape 3 7 (by decide) (by decide) (sample 1) spec.1 rep).mpr spec.2,
    by decide⟩

theorem changed : (sample 0).Nodup ∧ ¬ Traces (sample 0) 3 := by
  refine ⟨by decide +kernel, ?_⟩
  have inside : ∀ y ∈ suppliers, y ∈ sample 0 := by decide +kernel
  have desc : Desc suppliers child := by unfold Desc; decide +kernel
  have tie : agree (row 1 0 3 3) child = 1 ∧ agree (row 0 0 3 3) child = 2 ∧
      agree (row 4 4 0 6) child = 2 ∧ (∀ y ∈ suppliers, agree y child ≤ 2) := by
    decide +kernel
  intro tr
  obtain ⟨y, hy, win⟩ := tr suppliers (by decide +kernel) (by decide +kernel)
    (by decide) (fun _ h => inside _ h) child desc (row 0 0 3 3)
    (by decide +kernel) (by decide +kernel)
  rw [tie.2.1] at win
  exact Nat.not_lt_of_ge (tie.2.2.2 y hy) win

end Literal
end ShortTrace.Counts
