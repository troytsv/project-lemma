import Init

/- Fourth-power rectangles for Watson's 5 by 6 matrix (CJTCS 2016, p. 9).
   The paired diagonals and parity idea come from the supplied Watson dossier.
   Here the two endpoint orders are aligned locally before choosing one color.
   No generated pages or imported certificate. -/
namespace WatsonRect

set_option autoImplicit false

abbrev Row (k : Nat) := Fin k → Fin 5
abbrev Col (k : Nat) := Fin k → Fin 6

def M (i : Fin 5) (j : Fin 6) : Nat :=
  let line (a b c d e f : Nat) :=
    match j.val with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f
  match i.val with
  | 0 => line 1 1 1 0 0 0
  | 1 => line 1 0 0 1 1 0
  | 2 => line 0 1 0 1 0 1
  | 3 => line 0 0 1 0 1 1
  | _ => line 1 1 1 1 1 1

def Lit {k : Nat} (x : Row k) (y : Col k) : Prop :=
  ∀ i, M (x i) (y i) = 1

/-- Each label gives a Cartesian product. Every hit is a one and every one
    has exactly one label. Empty products are harmless for an upper bound. -/
def Partition (k m : Nat) : Prop :=
  ∃ (L : Row k → Fin m → Prop) (R : Fin m → Col k → Prop),
    (∀ x y i, L x i → R i y → Lit x y) ∧
    ∀ x y, Lit x y → ∃ i, L x i ∧ R i y ∧ ∀ j, L x j → R j y → j = i

/-- Natural addition and multiplication of binary entries, in printed orientation. -/
def Factors (k m : Nat) : Prop :=
  ∃ (A : Row k → Fin m → Bool) (B : Fin m → Col k → Bool), ∀ x y,
    ((List.finRange m).map (fun j => (A x j).toNat * (B j y).toNat)).sum =
    ((List.finRange k).map (fun i => M (x i) (y i))).prod

private theorem pointMass {m : Nat} (s : List (Fin m)) (i : Fin m) (hd : s.Nodup) :
    (s.map (fun j => if j = i then 1 else 0)).sum = (if i ∈ s then 1 else 0 : Nat) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp hd
    rw [List.map_cons, List.sum_cons, ih hs]
    by_cases h : a = i
    · subst a
      simp [ha]
    · simp [h, Ne.symm h]

theorem binary : ∀ i j, M i j = 0 ∨ M i j = 1 := by decide +kernel

theorem Partition.factors {k m : Nat} (part : Partition k m) : Factors k m := by
  classical
  obtain ⟨L, R, safe, cover⟩ := part
  refine ⟨fun x i => decide (L x i), fun i y => decide (R i y), ?_⟩
  intro x y
  let f (i : Fin m) := (decide (L x i)).toNat * (decide (R i y)).toNat
  change ((List.finRange m).map f).sum = _
  by_cases h : Lit x y
  · obtain ⟨i, hl, hr, unique⟩ := cover x y h
    have hf : f = (fun j => if j = i then 1 else 0) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [f, hl, hr]
      · by_cases hL : L x j
        · have hR : ¬ R j y := fun e => hj (unique j hL e)
          simp [f, hR, hj]
        · simp [f, hL, hj]
    have he : (fun i => M (x i) (y i)) = (fun _ => 1) := funext h
    rw [hf, pointMass _ _ (List.nodup_finRange _), ite_eq_left (List.mem_finRange _), he,
      List.map_const', List.prod_replicate_nat, Nat.one_pow]
  · have hf : f = (fun _ => 0) := by
      funext j
      by_cases hL : L x j
      · have hR : ¬ R j y := fun e => h (safe x y j hL e)
        simp [f, hR]
      · simp [f, hL]
    rw [hf, List.map_const', List.sum_replicate_nat, Nat.mul_zero]
    symm
    apply List.prod_eq_zero_iff_exists_zero_nat.mpr
    apply Classical.byContradiction
    intro hn
    apply h
    intro i
    exact (binary (x i) (y i)).resolve_left (fun e =>
      hn ⟨M (x i) (y i), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, e⟩)

-- Keep a single occurrence for each name, so mere list membership suffices.
private theorem indexBy {α : Type} {k m : Nat} (s : List α) (size : s.length = m)
    (L : Row k → α → Prop) (R : α → Col k → Prop)
    (safe : ∀ x y a, L x a → R a y → Lit x y)
    (cover : ∀ x y, Lit x y → ∃ a, a ∈ s ∧ L x a ∧ R a y ∧
      ∀ b, L x b → R b y → b = a) : Partition k m := by
  subst m
  let num (a : α) (h : a ∈ s) := Classical.choose (List.get_of_mem h)
  have back (a : α) (h : a ∈ s) : s.get (num a h) = a :=
    Classical.choose_spec (List.get_of_mem h)
  refine ⟨fun x j => ∃ a, ∃ h : a ∈ s, num a h = j ∧ L x a,
          fun j y => R (s.get j) y, ?_, ?_⟩
  · rintro x y j ⟨a, ha, eq, hl⟩ hr
    subst j
    rw [back a ha] at hr
    exact safe x y a hl hr
  · intro x y hx
    obtain ⟨a, ha, hl, hr, only⟩ := cover x y hx
    refine ⟨num a ha, ⟨a, ha, rfl, hl⟩, ?_, ?_⟩
    · change R (s.get (num a ha)) y
      rw [back a ha]
      exact hr
    · rintro j ⟨b, hb, eq, bl⟩ br
      subst j
      rw [back b hb] at br
      have e := only b bl br
      subst b
      rfl

private def grid {α β : Type} (s : List α) (t : List β) : List (α × β) :=
  s.flatMap fun a => t.map fun b => (a, b)

private theorem grid_mem {α β : Type} {s : List α} {t : List β} {a : α} {b : β}
    (ha : a ∈ s) (hb : b ∈ t) : (a, b) ∈ grid s t :=
  List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

private theorem grid_length {α β : Type} (s : List α) (t : List β) :
    (grid s t).length = s.length * t.length := by
  unfold grid
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

-- The two endpoints are ordered increasingly. A star accepts either endpoint.
private def tip (e : Fin 6) (b : Bool) : Fin 4 :=
  match e.val with
  | 0 => if b then 1 else 0
  | 1 => if b then 2 else 0
  | 2 => if b then 3 else 0
  | 3 => if b then 2 else 1
  | 4 => if b then 3 else 1
  | _ => if b then 3 else 2

private abbrev fits (a : Fin 5) (v : Fin 4) : Prop := a = 4 ∨ a.val = v.val

private theorem edge : ∀ a e, M a e = 1 ↔ ∃ b, fits a (tip e b) := by decide +kernel

private theorem fixed : ∀ a e b c, a ≠ (4 : Fin 5) →
    fits a (tip e b) → fits a (tip e c) → b = c := by decide +kernel

private abbrev Bits := Fin 4 → Bool
private abbrev Vertex := Fin 4 → Fin 4
private def corner (y : Col 4) (b : Bits) : Vertex := fun i => tip (y i) (b i)

private def cross (e f : Fin 6) : Bool :=
  (tip e false == tip f true) || (tip e true == tip f false)

-- If a pair produces a diagonal, its XOR is predetermined.
private theorem align : ∀ e f b c, tip e b = tip f c → (b ^^ c) = cross e f := by
  decide +kernel

private def parity (b : Bits) := (b 0 ^^ b 1) ^^ (b 2 ^^ b 3)
private def target (y : Col 4) := !(cross (y 0) (y 1) ^^ cross (y 2) (y 3))
private abbrev paired (v : Vertex) : Prop := v 0 = v 1 ∧ v 2 = v 3

private theorem avoids {y : Col 4} {b : Bits} (hb : parity b = target y) :
    ¬ paired (corner y b) := by
  rintro ⟨h₁, h₂⟩
  unfold parity target at hb
  rw [align (y 0) (y 1) (b 0) (b 1) h₁, align (y 2) (y 3) (b 2) (b 3) h₂] at hb
  exact (Bool.eq_not_self _).mp hb

-- Only the old bits, the missing position and the requested parity matter.
private theorem freeBit : ∀ (p : Fin 4) (a b c d t : Bool),
    let f := fun z : Bool =>
      ((if (0 : Fin 4) = p then z else a) ^^ (if (1 : Fin 4) = p then z else b)) ^^
      ((if (2 : Fin 4) = p then z else c) ^^ (if (3 : Fin 4) = p then z else d))
    ∃ z, f z = t ∧ ∀ w, f w = t → w = z := by decide +kernel

private theorem finish (p : Fin 4) (u : Bits) (t : Bool) :
    ∃ b : Bits, parity b = t ∧ (∀ i, i ≠ p → b i = u i) ∧
      ∀ w : Bits, parity w = t → (∀ i, i ≠ p → w i = u i) → w = b := by
  let writeBit (z : Bool) : Bits := fun i => if i = p then z else u i
  have sol : ∃ z, parity (writeBit z) = t ∧ ∀ w, parity (writeBit w) = t → w = z :=
    freeBit p (u 0) (u 1) (u 2) (u 3) t
  obtain ⟨z, hz, only⟩ := sol
  refine ⟨writeBit z, hz, ?_, ?_⟩
  · intro i hi
    exact ite_eq_right hi
  · intro w hw he
    have eq : w = writeBit (w p) := by
      funext i
      by_cases hi : i = p
      · subst i
        simp [writeBit]
      · simp [writeBit, hi, he i hi]
    exact eq.trans (congrArg writeBit (only (w p) ((congrArg parity eq.symm).trans hw)))

private abbrev single (x : Row 4) : Prop :=
  ∃ p, x p = 4 ∧ ∀ i, x i = 4 → i = p

private def agrees (x : Row 4) (v : Vertex) : Prop := ∀ i, fits (x i) (v i)

private theorem filling {x : Row 4} {y : Col 4} (h : Lit x y) (hs : single x) :
    ∃ b : Bits, parity b = target y ∧ agrees x (corner y b) ∧
      ∀ w, parity w = target y → agrees x (corner y w) → w = b := by
  obtain ⟨p, hp, one⟩ := hs
  let u : Bits := fun i => Classical.choose ((edge (x i) (y i)).mp (h i))
  have hu (i : Fin 4) : fits (x i) (tip (y i) (u i)) :=
    Classical.choose_spec ((edge (x i) (y i)).mp (h i))
  obtain ⟨b, hb, same, only⟩ := finish p u (target y)
  refine ⟨b, hb, ?_, ?_⟩
  · intro i
    by_cases hi : i = p
    · subst i
      exact Or.inl hp
    · change fits (x i) (tip (y i) (b i))
      rw [same i hi]
      exact hu i
  · intro w hw hw'
    apply only w hw
    intro i hi
    exact fixed (x i) (y i) (w i) (u i) (fun e => hi (one i e)) (hw' i) (hu i)

-- Enumerate only the rectangle names. No tensor cells are enumerated.
private def words (q : Nat) : List (Fin 4 → Fin q) :=
  let ps := grid (List.finRange q) (List.finRange q)
  (grid ps ps).map fun t i =>
    match i.val with
    | 0 => t.1.1 | 1 => t.1.2 | 2 => t.2.1 | _ => t.2.2

private theorem allWords {q : Nat} (x : Fin 4 → Fin q) : x ∈ words q := by
  unfold words
  refine List.mem_map.mpr ⟨((x 0, x 1), (x 2, x 3)),
    grid_mem (grid_mem (List.mem_finRange _) (List.mem_finRange _))
             (grid_mem (List.mem_finRange _) (List.mem_finRange _)), ?_⟩
  apply funext
  exact Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_succ.mpr ⟨rfl,
    Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_one.mpr rfl⟩⟩⟩

private abbrev Tag := Sum (Row 4) Vertex

private def labels : List Tag :=
  ((words 5).filter (fun x => decide (¬ single x))).map (fun x => (Sum.inl x : Tag)) ++
  ((words 4).filter (fun v => decide (¬ paired v))).map (fun v => (Sum.inr v : Tag))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem labelCount : labels.length = 609 := by decide +kernel

private def leftSet (x : Row 4) : Tag → Prop
  | .inl a => ¬ single x ∧ x = a
  | .inr v => single x ∧ agrees x v

private def rightSet : Tag → Col 4 → Prop
  | .inl a, y => Lit a y
  | .inr v, y => ∃ b, parity b = target y ∧ v = corner y b

theorem fourth : Partition 4 609 := by
  refine indexBy labels labelCount leftSet rightSet ?_ ?_
  · intro x y a hx hy
    cases a with
    | inl u =>
      change ¬ single x ∧ x = u at hx
      rw [hx.2]
      exact hy
    | inr v =>
      change single x ∧ agrees x v at hx
      change ∃ b, parity b = target y ∧ v = corner y b at hy
      obtain ⟨b, _, he⟩ := hy
      subst v
      intro i
      exact (edge (x i) (y i)).mpr ⟨b i, hx.2 i⟩
  · intro x y h
    by_cases hs : single x
    · obtain ⟨b, hb, same, only⟩ := filling h hs
      refine ⟨.inr (corner y b), ?_, ⟨hs, same⟩, ⟨b, hb, rfl⟩, ?_⟩
      · unfold labels
        exact List.mem_append_right _ (List.mem_map.mpr ⟨corner y b,
          List.mem_filter.mpr ⟨allWords _, decide_eq_true (avoids hb)⟩, rfl⟩)
      · intro a hx hy
        cases a with
        | inl u =>
          change ¬ single x ∧ x = u at hx
          exact False.elim (hx.1 hs)
        | inr v =>
          change single x ∧ agrees x v at hx
          change ∃ w, parity w = target y ∧ v = corner y w at hy
          obtain ⟨w, hw, he⟩ := hy
          subst v
          rw [only w hw hx.2]
    · refine ⟨.inl x, ?_, ⟨hs, rfl⟩, h, ?_⟩
      · unfold labels
        exact List.mem_append_left _ (List.mem_map.mpr ⟨x,
          List.mem_filter.mpr ⟨allWords _, decide_eq_true hs⟩, rfl⟩)
      · intro a hx _
        cases a with
        | inl u =>
          change ¬ single x ∧ x = u at hx
          rw [hx.2]
        | inr v =>
          change single x ∧ agrees x v at hx
          exact False.elim (hs hx.1)

theorem fourth_factors : Factors 4 609 := fourth.factors

-- Append one copy of the five single-row rectangles, in the first coordinate.
private theorem extend {k m : Nat} (h : Partition k m) : Partition (k + 1) (m * 5) := by
  obtain ⟨L, R, safe, cover⟩ := h
  let A (x : Row (k + 1)) (p : Fin m × Fin 5) :=
    L (fun i => x i.succ) p.1 ∧ x 0 = p.2
  let B (p : Fin m × Fin 5) (y : Col (k + 1)) :=
    R p.1 (fun i => y i.succ) ∧ M p.2 (y 0) = 1
  refine indexBy (grid (List.finRange m) (List.finRange 5))
    (by rw [grid_length, List.length_finRange, List.length_finRange]) A B ?_ ?_
  · intro x y p ha hb
    refine Fin.forall_fin_succ.mpr ⟨?_, safe _ _ p.1 ha.1 hb.1⟩
    rw [ha.2]
    exact hb.2
  · intro x y hxy
    have split : M (x 0) (y 0) = 1 ∧
        Lit (fun i : Fin k => x i.succ) (fun i => y i.succ) :=
      Fin.forall_fin_succ.mp hxy
    obtain ⟨i, hi, hj, only⟩ := cover _ _ split.2
    refine ⟨(i, x 0), grid_mem (List.mem_finRange _) (List.mem_finRange _),
      ⟨hi, rfl⟩, ⟨hj, split.1⟩, ?_⟩
    intro q ha hb
    change (q.1, q.2) = (i, x 0)
    rw [only q.1 ha.1 hb.1, ha.2]

private theorem more (n : Nat) : Partition (4 + n) (609 * 5^n) ∧ 609 * 5^n < 5^(4 + n) := by
  induction n with
  | zero => exact ⟨fourth, by decide⟩
  | succ n ih =>
    rw [Nat.add_succ 4 n, Nat.pow_succ 5 n, ← Nat.mul_assoc 609 (5^n) 5,
      Nat.pow_succ 5 (4 + n)]
    exact ⟨extend ih.1, Nat.mul_lt_mul_of_pos_right ih.2 (by decide)⟩

theorem from_four (k : Nat) (hk : 4 ≤ k) :
    Partition k (609 * 5^(k - 4)) ∧ 609 * 5^(k - 4) < 5^k := by
  have h := more (k - 4)
  rw [Nat.add_sub_of_le hk] at h
  exact h

theorem factors_from_four (k : Nat) (hk : 4 ≤ k) :
    Factors k (609 * 5^(k - 4)) ∧ 609 * 5^(k - 4) < 5^k :=
  ⟨(from_four k hk).1.factors, (from_four k hk).2⟩

end WatsonRect
