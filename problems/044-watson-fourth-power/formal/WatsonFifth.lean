import WatsonRect

/- The two Watson constructions in Watson.md.  Fixed odd parity absorbs eight
   ordinary rows at length four.  At five it absorbs sixteen, and the separate
   leading-wildcard layer uses the paired construction from WatsonRect.
   Only rectangle labels are counted by reduction.  The proof on entries uses
   the original M, Lit, Partition and Factors throughout. -/
namespace WatsonFifth

open WatsonRect
set_option autoImplicit false
noncomputable section

/- The parent's indexing lemma and endpoint facts are private.  Keep local
   copies here so that the checked WatsonRect module needs no changes. -/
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

/- A chart is allowed to work only on specified rows.  Good includes
   uniqueness among *all* tags, with a listed tag witnessing each one. -/
private structure Chart (k : Nat) where
  Tag : Type
  names : List Tag
  L : Row k → Tag → Prop
  R : Tag → Col k → Prop

private def Chart.Good {k : Nat} (c : Chart k) (x : Row k) : Prop :=
  (∀ y a, c.L x a → c.R a y → Lit x y) ∧
  ∀ y, Lit x y → ∃ a, a ∈ c.names ∧ c.L x a ∧ c.R a y ∧
    ∀ b, c.L x b → c.R b y → b = a

private theorem compileChart {k m : Nat} (c : Chart k) (n : c.names.length = m)
    (good : ∀ x, c.Good x) : Partition k m :=
  indexBy c.names n c.L c.R (fun x => (good x).1) (fun x => (good x).2)

-- Branch on a row predicate only.  The right sets are independent of x.
private def branch {k : Nat} (P : Row k → Prop) (a b : Chart k) : Chart k where
  Tag := Sum a.Tag b.Tag
  names := a.names.map Sum.inl ++ b.names.map Sum.inr
  L := fun x t => match t with
    | .inl i => P x ∧ a.L x i
    | .inr j => ¬ P x ∧ b.L x j
  R := fun t => match t with
    | .inl i => a.R i
    | .inr j => b.R j

private theorem branch_size {k : Nat} (P : Row k → Prop) (a b : Chart k) :
    (branch P a b).names.length = a.names.length + b.names.length := by
  simp [branch]

private theorem branch_good {k : Nat} (P : Row k → Prop) (a b : Chart k) (x : Row k)
    (ha : P x → a.Good x) (hb : ¬ P x → b.Good x) : (branch P a b).Good x := by
  constructor
  · intro y t hl hr
    cases t with
    | inl i =>
      change P x ∧ a.L x i at hl
      exact (ha hl.1).1 y i hl.2 hr
    | inr j =>
      change ¬ P x ∧ b.L x j at hl
      exact (hb hl.1).1 y j hl.2 hr
  · intro y h
    by_cases hp : P x
    · obtain ⟨i, hi, hl, hr, only⟩ := (ha hp).2 y h
      refine ⟨.inl i, ?_, ⟨hp, hl⟩, hr, ?_⟩
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
      · intro t hx hy
        cases t with
        | inl j =>
          change P x ∧ a.L x j at hx
          rw [only j hx.2 hy]
        | inr j =>
          change ¬ P x ∧ b.L x j at hx
          exact False.elim (hx.1 hp)
    · obtain ⟨i, hi, hl, hr, only⟩ := (hb hp).2 y h
      refine ⟨.inr i, ?_, ⟨hp, hl⟩, hr, ?_⟩
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
      · intro t hx hy
        cases t with
        | inl j =>
          change P x ∧ a.L x j at hx
          exact False.elim (hp hx.1)
        | inr j =>
          change ¬ P x ∧ b.L x j at hx
          rw [only j hx.2 hy]

private def tail {k : Nat} {α : Type} (x : Fin (k+1) → α) : Fin k → α :=
  fun i => x i.succ

private def prepend {q k : Nat} (a : Fin q) (x : Fin k → Fin q) : Fin (k+1) → Fin q :=
  Fin.cases (motive := fun _ => Fin q) a x

-- Explicit recursors avoid compiler-generated recursive implementations.
private def words (q k : Nat) : List (Fin k → Fin q) :=
  Nat.rec (motive := fun n => List (Fin n → Fin q))
    [fun i => Fin.elim0 i]
    (fun _ ws => (List.finRange q).flatMap fun a => ws.map (prepend a)) k

private theorem allWords {q k : Nat} (x : Fin k → Fin q) : x ∈ words q k := by
  induction k with
  | zero =>
    change x ∈ [fun i : Fin 0 => (Fin.elim0 i : Fin q)]
    exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    change x ∈ (List.finRange q).flatMap (fun a => (words q n).map (prepend a))
    refine List.mem_flatMap.mpr ⟨x 0, List.mem_finRange _,
      List.mem_map.mpr ⟨tail x, ih _, ?_⟩⟩
    apply funext
    exact Fin.forall_fin_succ.mpr ⟨rfl, fun _ => rfl⟩

private def separate {k : Nat} (P : Row k → Prop) [DecidablePred P] : Chart k where
  Tag := Row k
  names := (words 5 k).filter fun x => decide (P x)
  L x u := x = u
  R := Lit

private theorem separate_good {k : Nat} (P : Row k → Prop) [DecidablePred P]
    (x : Row k) (h : P x) : (separate P).Good x := by
  constructor
  · intro y a hl hr
    change x = a at hl
    subst a
    exact hr
  · intro y hy
    refine ⟨x, ?_, rfl, hy, ?_⟩
    · exact List.mem_filter.mpr ⟨allWords _, decide_eq_true h⟩
    · intro a eq _
      change x = a at eq
      exact eq.symm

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

private abbrev Bits (k : Nat) := Fin k → Bool
private abbrev Vertex (k : Nat) := Fin k → Fin 4
private def corner {k : Nat} (y : Col k) (b : Bits k) : Vertex k := fun i => tip (y i) (b i)
private def parity (k : Nat) : Bits k → Bool :=
  Nat.rec (motive := fun n => Bits n → Bool)
    (fun _ => false) (fun _ rest b => b 0 ^^ rest (tail b)) k

-- A one-coordinate change reverses parity, also in the final position.
private theorem flip {k : Nat} (p : Fin k) (a b : Bits k)
    (same : ∀ i, i ≠ p → a i = b i) (diff : a p ≠ b p) :
    parity k a ≠ parity k b := by
  induction k with
  | zero => exact Fin.elim0 p
  | succ n ih =>
    change (a 0 ^^ parity n (tail a)) ≠ (b 0 ^^ parity n (tail b))
    cases p using Fin.cases with
    | zero =>
      have eq : tail a = tail b := funext fun i => same i.succ (Fin.succ_ne_zero i)
      rw [eq]
      have left : ∀ u v w : Bool, u ≠ v → (u ^^ w) ≠ (v ^^ w) := by decide +kernel
      exact left _ _ _ diff
    | succ j =>
      rw [same 0 (Ne.symm (Fin.succ_ne_zero j))]
      have right : ∀ u v w : Bool, v ≠ w → (u ^^ v) ≠ (u ^^ w) := by decide +kernel
      exact right _ _ _ (ih j (tail a) (tail b)
        (fun i h => same i.succ (fun e => h (Fin.succ_inj.mp e))) diff)

private theorem solveBit (f : Bool → Bool) (neq : f false ≠ f true) (t : Bool) :
    ∃ z, f z = t ∧ ∀ w, f w = t → w = z := by
  have onto : ∀ a b c : Bool, a ≠ b → a = c ∨ b = c := by decide +kernel
  have inj : ∀ a b, f a = f b → a = b := by
    intro a b eq
    cases a <;> cases b
    · rfl
    · exact False.elim (neq eq)
    · exact False.elim (neq eq.symm)
    · rfl
  rcases onto _ _ t neq with eq | eq
  · exact ⟨false, eq, fun w hw => inj w false (hw.trans eq.symm)⟩
  · exact ⟨true, eq, fun w hw => inj w true (hw.trans eq.symm)⟩

private theorem finish {k : Nat} (p : Fin k) (u : Bits k) (t : Bool) :
    ∃ b : Bits k, parity k b = t ∧ (∀ i, i ≠ p → b i = u i) ∧
      ∀ w : Bits k, parity k w = t → (∀ i, i ≠ p → w i = u i) → w = b := by
  let writeBit (z : Bool) : Bits k := fun i => if i = p then z else u i
  have h : parity k (writeBit false) ≠ parity k (writeBit true) := by
    apply flip p
    · intro i hi
      simp [writeBit, hi]
    · simp [writeBit]
  obtain ⟨z, hz, only⟩ := solveBit (fun z => parity k (writeBit z)) h t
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
    exact eq.trans (congrArg writeBit (only (w p) ((congrArg (parity k) eq.symm).trans hw)))

private abbrev single {k : Nat} (x : Row k) : Prop :=
  ∃ p, x p = 4 ∧ ∀ i, x i = 4 → i = p

private def agrees {k : Nat} (x : Row k) (v : Vertex k) : Prop := ∀ i, fits (x i) (v i)

private def Filled {k : Nat} (x : Row k) (y : Col k) (t : Bool) : Prop :=
  ∃ b : Bits k, parity k b = t ∧ agrees x (corner y b) ∧
    ∀ w, parity k w = t → agrees x (corner y w) → w = b

private theorem filling {k : Nat} {x : Row k} {y : Col k} (h : Lit x y)
    (hs : single x) (t : Bool) : Filled x y t := by
  obtain ⟨p, hp, one⟩ := hs
  let u : Bits k := fun i => Classical.choose ((edge (x i) (y i)).mp (h i))
  have hu (i : Fin k) : fits (x i) (tip (y i) (u i)) :=
    Classical.choose_spec ((edge (x i) (y i)).mp (h i))
  obtain ⟨b, hb, same, only⟩ := finish p u t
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

/- Each star is indexed by the actual vertex, so the same label at two
   columns is a single rectangle.  No choice of row enters its right set. -/
private def stars {k : Nat} (target : Col k → Bool) (skip : Vertex k → Prop)
    [DecidablePred skip] : Chart k where
  Tag := Vertex k
  names := (words 4 k).filter fun v => decide (¬ skip v)
  L := agrees
  R v y := ∃ b, parity k b = target y ∧ v = corner y b

private theorem stars_good {k : Nat} (target : Col k → Bool) (skip : Vertex k → Prop)
    [DecidablePred skip] (x : Row k)
    (avoid : ∀ y b, parity k b = target y → ¬ skip (corner y b))
    (fill : ∀ y, Lit x y → Filled x y (target y)) :
    (stars target skip).Good x := by
  constructor
  · intro y v hl hr
    change agrees x v at hl
    change ∃ b, parity k b = target y ∧ v = corner y b at hr
    obtain ⟨b, _, he⟩ := hr
    subst v
    intro i
    exact (edge (x i) (y i)).mpr ⟨b i, hl i⟩
  · intro y h
    obtain ⟨b, hb, same, only⟩ := fill y h
    refine ⟨corner y b, ?_, same, ⟨b, hb, rfl⟩, ?_⟩
    · exact List.mem_filter.mpr ⟨allWords _, decide_eq_true (avoid y b hb)⟩
    · intro v hl hr
      change agrees x v at hl
      change ∃ w, parity k w = target y ∧ v = corner y w at hr
      obtain ⟨w, hw, he⟩ := hr
      exact he.trans (congrArg (corner y) (only w hw (he ▸ hl)))

-- Extreme letters occupy a prescribed endpoint whenever they occur.
private abbrev extreme {q k : Nat} (x : Fin k → Fin q) : Prop :=
  ∀ i, (x i).val = 0 ∨ (x i).val = 3

private def signs {q k : Nat} (x : Fin k → Fin q) : Bits k :=
  fun i => (x i).val == 3

private abbrev attached {k : Nat} (x : Row k) : Prop :=
  extreme x ∧ parity k (signs x) = true

private abbrev dropped {k : Nat} (v : Vertex k) : Prop :=
  extreme v ∧ parity k (signs v) = false

private abbrev mixed {k : Nat} (x : Row k) : Prop := single x ∨ attached x

private theorem row_bit : ∀ (a : Fin 5) e b, a.val = 0 ∨ a.val = 3 →
    fits a (tip e b) → b = (a.val == 3) := by decide +kernel

private theorem vertex_bit : ∀ e b, (tip e b).val = 0 ∨ (tip e b).val = 3 →
    b = ((tip e b).val == 3) := by decide +kernel

private theorem odd_filled {k : Nat} {x : Row k} {y : Col k} (h : Lit x y)
    (hx : attached x) : Filled x y true := by
  let u : Bits k := fun i => Classical.choose ((edge (x i) (y i)).mp (h i))
  have hu : agrees x (corner y u) :=
    fun i => Classical.choose_spec ((edge (x i) (y i)).mp (h i))
  have same (w : Bits k) (hw : agrees x (corner y w)) : w = signs x :=
    funext fun i => row_bit (x i) (y i) (w i) (hx.1 i) (hw i)
  exact ⟨u, (congrArg (parity k) (same u hu)).trans hx.2, hu,
    fun w _ hw => (same w hw).trans (same u hu).symm⟩

private def oddStars (k : Nat) : Chart k := stars (k := k) (fun _ => true) dropped

private theorem odd_good {k : Nat} (x : Row k) (hx : mixed x) : (oddStars k).Good x := by
  refine stars_good (k := k) (fun _ => true) dropped x ?_ ?_
  · intro y b hb hd
    have e : b = signs (corner y b) :=
      funext fun i => vertex_bit (y i) (b i) (hd.1 i)
    have bad : true = false := hb.symm.trans ((congrArg (parity k) e).trans hd.2)
    cases bad
  · intro y h
    exact hx.elim (fun hs => filling h hs true) (fun ha => odd_filled h ha)

-- Reuse the two-pair parity rule only on a four-place, one-wildcard suffix.
private def cross (e f : Fin 6) : Bool :=
  (tip e false == tip f true) || (tip e true == tip f false)

-- If a pair produces a diagonal, its XOR is predetermined.
private theorem align : ∀ e f b c, tip e b = tip f c → (b ^^ c) = cross e f := by
  decide +kernel

private def goal4 (y : Col 4) := !(cross (y 0) (y 1) ^^ cross (y 2) (y 3))
private abbrev paired (v : Vertex 4) : Prop := v 0 = v 1 ∧ v 2 = v 3

private theorem conflict : ∀ a b c d u v : Bool,
    (a ^^ b) = u → (c ^^ d) = v →
    (a ^^ (b ^^ (c ^^ (d ^^ false)))) ≠ !(u ^^ v) := by decide +kernel

private def adaptive : Chart 4 := stars goal4 paired

private theorem adaptive_good (x : Row 4) (hs : single x) : adaptive.Good x := by
  refine stars_good goal4 paired x ?_ (fun y h => filling h hs (goal4 y))
  intro y b hb hp
  exact conflict (b 0) (b 1) (b 2) (b 3) _ _
    (align (y 0) (y 1) (b 0) (b 1) hp.1)
    (align (y 2) (y 3) (b 2) (b 3) hp.2) hb

private abbrev special (x : Row 5) : Prop := x 0 = 4 ∧ single (tail x)

private def suffixChart : Chart 5 where
  Tag := adaptive.Tag
  names := adaptive.names
  L x i := adaptive.L (tail x) i
  R i y := adaptive.R i (tail y)

private theorem wild : ∀ j, M 4 j = 1 := by decide +kernel

private theorem suffix_good (x : Row 5) (hs : special x) : suffixChart.Good x := by
  obtain ⟨safe, cover⟩ := adaptive_good (tail x) hs.2
  constructor
  · intro y a hl hr
    change ∀ i, M (x i) (y i) = 1
    refine Fin.forall_fin_succ.mpr ⟨?_, safe (tail y) a hl hr⟩
    rw [hs.1]
    exact wild _
  · intro y hy
    exact cover (tail y) (fun i => hy i.succ)

private abbrev other4 (x : Row 4) : Prop := ¬ mixed x
private abbrev other5 (x : Row 5) : Prop := ¬ mixed x ∧ ¬ special x

private def four : Chart 4 :=
  branch mixed (oddStars 4) (separate other4)

private def five : Chart 5 :=
  branch mixed (oddStars 5) (branch special suffixChart (separate other5))

-- The only reductions over word lists.  These are counts, not cell checks.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem count4 : (oddStars 4).names.length = 248 ∧
    (separate other4).names.length = 361 ∧
    ((words 5 4).filter fun x => decide (attached x)).length = 8 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem count5stars : (oddStars 5).names.length = 1008 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem count5suffix : suffixChart.names.length = 240 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem count5other : (separate other5).names.length = 1573 := by decide +kernel

/-- Fixed odd parity, including the eight attached ordinary rows. -/
theorem fixed_fourth : Partition 4 609 := by
  refine compileChart four ?_ ?_
  · unfold four
    rw [branch_size, count4.1, count4.2.1]
  · intro x
    exact branch_good mixed (oddStars 4) (separate other4) x (odd_good x)
      (separate_good other4 x)

theorem fixed_fourth_factors : Factors 4 609 := fixed_fourth.factors

/-- The leading wildcard lets the four-place rule serve 256 rows with 240 labels. -/
theorem fifth : Partition 5 2821 := by
  refine compileChart five ?_ ?_
  · unfold five
    rw [branch_size, branch_size, count5stars, count5suffix, count5other]
  · intro x
    refine branch_good mixed (oddStars 5) (branch special suffixChart (separate other5))
      x (odd_good x) ?_
    intro hm
    exact branch_good special suffixChart (separate other5) x (suffix_good x)
      (fun hs => separate_good other5 x ⟨hm, hs⟩)

theorem fifth_factors : Factors 5 2821 := fifth.factors

/- Original-board controls.  The ordinary row 10000 can use its own star at
   (01)^5 but cannot be fully attached: at (12,01,01,01,01) all bits are low.
   Both columns really have a one. -/
private def inner : Row 5 := fun i => if i = 0 then 1 else 0
private def high : Col 5 := fun _ => 0
private def low : Col 5 := fun i => if i = 0 then 3 else 0

private theorem switch_test :
    Lit inner high ∧ Lit inner low ∧ other5 inner ∧
    (∃ b, parity 5 b = true ∧ agrees inner (corner high b)) ∧
    ¬ (∃ b, parity 5 b = true ∧ agrees inner (corner low b)) := by
  refine ⟨?_, ?_, ?_, ⟨fun i => decide (i = 0), ?_, ?_⟩, ?_⟩
  · unfold Lit
    decide +kernel
  · unfold Lit
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold agrees
    decide +kernel
  · rintro ⟨b, hb, ha⟩
    have ordinary : ∀ i, inner i ≠ 4 := by decide +kernel
    have lo : ∀ i, fits (inner i) (tip (low i) false) := by decide +kernel
    have eq : b = fun _ => false :=
      funext fun i => fixed (inner i) (low i) (b i) false (ordinary i) (ha i) (lo i)
    rw [eq] at hb
    exact Bool.false_ne_true hb

-- Changing only the front letter moves the row from the suffix to the main layer.
private def boundary (a : Fin 5) : Row 5 := fun i =>
  if i = 0 then a else if i = 1 then 4 else 0

private theorem layer_test : special (boundary 4) ∧ ¬ mixed (boundary 4) ∧
    ¬ special (boundary 0) ∧ mixed (boundary 0) := by decide +kernel

end
end WatsonFifth
