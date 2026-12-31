import WatsonBoxes

/- The full-star model for Watson's matrix. A label chooses its rows
   independently of its columns. A center may occur on many labels. -/
namespace WatsonFull

open WatsonRect WatsonTagged WatsonBoxes
set_option autoImplicit false
noncomputable section
variable {k m : Nat}

abbrev Key (k : Nat) := Sum (Row k) (Word k)

def plain (w : Word k) : Row k := fun i => (w i).castSucc

def eraseAt (w : Word k) (p : Fin k) : Row k :=
  fun i => if i = p then 4 else (w i).castSucc

def Erased (r : Row k) (w : Word k) : Prop := ∃ p, r = eraseAt w p
def Single (r : Row k) : Prop := ∃ w, Erased r w

def Legal : Key k → Prop
  | .inl r => ¬ Single r
  | .inr _ => True

def Left : Key k → Bool → Row k → Prop
  | .inl s, _, r => r = s
  | .inr w, b, r => Erased r w ∨ (b = true ∧ r = plain w)

/-- Singleton labels are for zero or at least two wildcards. Otherwise
    take every one-coordinate erasure of w and optionally w itself.
    Each label has its own bit and any column mask, possibly empty. -/
def Rectangles (t : Fin m → Key k) (b : Fin m → Bool) (R : Fin m → Col k → Prop) : Prop :=
  (∀ i, Legal (t i)) ∧
  (∀ r e i, Left (t i) (b i) r → R i e → Lit r e) ∧
  ∀ r e, Lit r e → ∃ i, Left (t i) (b i) r ∧ R i e ∧
    ∀ j, Left (t j) (b j) r → R j e → j = i

def Restricted (k m : Nat) : Prop :=
  ∃ t : Fin m → Key k, ∃ b R, Rectangles t b R

theorem Restricted.partition (h : Restricted k m) : Partition k m := by
  obtain ⟨t, b, R, _, safe, cover⟩ := h
  exact ⟨fun r i => Left (t i) (b i) r, R, safe, cover⟩

private theorem ordinary : ∀ x : Fin 4, x.castSucc ≠ (4 : Fin 5) := by decide +kernel

private theorem plain_inj {w z : Word k} (h : plain w = plain z) : w = z :=
  funext fun i => Fin.castSucc_inj.mp (congrFun h i)

private theorem spot (w : Word k) (p i : Fin k) : eraseAt w p i = 4 ↔ i = p := by
  change (if i = p then (4 : Fin 5) else (w i).castSucc) = 4 ↔ i = p
  by_cases hi : i = p
  · exact ⟨fun _ => hi, fun _ => ite_eq_left hi⟩
  · exact ⟨fun eq => False.elim (ordinary (w i) ((ite_eq_right hi).symm.trans eq)),
      fun eq => False.elim (hi eq)⟩

theorem single_iff (r : Row k) : Single r ↔ ∃ p, r p = 4 ∧ ∀ i, r i = 4 → i = p := by
  constructor
  · rintro ⟨w, p, rfl⟩
    exact ⟨p, (spot w p p).mpr rfl, fun i => (spot w p i).mp⟩
  · rintro ⟨p, hp, one⟩
    have lift : ∀ a : Fin 5, ∃ d : Fin 4, a = 4 ∨ a = d.castSucc := by decide +kernel
    let w : Word k := fun i => Classical.choose (lift (r i))
    refine ⟨w, p, ?_⟩
    funext i
    by_cases e : i = p
    · subst i
      exact hp.trans ((spot w p p).mpr rfl).symm
    · have u : r i = 4 ∨ r i = (w i).castSucc := Classical.choose_spec (lift (r i))
      change r i = if i = p then 4 else (w i).castSucc
      rw [ite_eq_right e]
      exact u.resolve_left (fun h => e (one i h))

private theorem not_single (w : Word k) : ¬ Single (plain w) := by
  intro h
  obtain ⟨p, hp, _⟩ := (single_iff _).mp h
  exact ordinary _ hp

private theorem erase_eq {x y : Word k} {p q : Fin k} :
    eraseAt x p = eraseAt y q ↔ p = q ∧ ∀ i, i ≠ p → x i = y i := by
  constructor
  · intro e
    have ep := (spot y q p).mp ((congrFun e p).symm.trans ((spot x p p).mpr rfl))
    subst q
    refine ⟨rfl, ?_⟩
    intro i hi
    have h := congrFun e i
    simpa only [eraseAt, ite_eq_right hi, Fin.castSucc_inj] using h
  · rintro ⟨rfl, off⟩
    funext i
    by_cases hi : i = p
    · simp [eraseAt, hi]
    · simp [eraseAt, hi, off i hi]

private theorem erase_lit {e : Col k} {x : Word k} (hx : Inside e x) (p : Fin k) :
    Lit (eraseAt x p) e := by
  intro i
  by_cases hi : i = p
  · have wildcard : ∀ j : Fin 6, M 4 j = 1 := by decide +kernel
    exact (congrArg (fun a => M a (e i)) ((spot x p i).mpr hi)).trans (wildcard (e i))
  · change M (if i = p then 4 else (x i).castSucc) (e i) = 1
    rw [ite_eq_right hi]
    exact hx i

private def write (w : Word k) (p : Fin k) (a : Fin 4) : Word k :=
  fun i => if i = p then a else w i

private theorem erase_write (w : Word k) (p : Fin k) (a : Fin 4) :
    eraseAt (write w p a) p = eraseAt w p :=
  erase_eq.mpr ⟨rfl, fun _ h => ite_eq_right h⟩

-- Every lit erasure has two compatible endpoints.
private theorem pair {r : Row k} {e : Col k} (one : Single r) (lit : Lit r e) :
    ∃ (x y : Word k) (p : Fin k), Inside e x ∧ Inside e y ∧
       x p ≠ y p ∧ r = eraseAt x p ∧ r = eraseAt y p := by
  obtain ⟨w, p, rfl⟩ := one
  obtain ⟨l, h, lt, ends⟩ := endpoints (e p)
  have ins (d : Fin 4) (mem : d = l ∨ d = h) : Inside e (write w p d) := by
    intro i
    by_cases hi : i = p
    · subst i
      simpa only [write, ite_true] using (ends d).mpr mem
    · have he := lit i
      simpa only [write, eraseAt, ite_eq_right hi] using he
  refine ⟨write w p l, write w p h, p, ins l (.inl rfl), ins h (.inr rfl), ?_,
    (erase_write w p l).symm, (erase_write w p h).symm⟩
  simpa only [write, ite_true] using (Fin.ne_of_lt lt)

private theorem either_end {e : Col k} {x y z : Word k} {p : Fin k}
    (hx : Inside e x) (hy : Inside e y) (hz : Inside e z)
    (diff : x p ≠ y p) (same : eraseAt x p = eraseAt y p)
    (touch : Erased (eraseAt x p) z) : z = x ∨ z = y := by
  have two : ∀ (j : Fin 6) (a b c : Fin 4),
      M a.castSucc j = 1 → M b.castSucc j = 1 → M c.castSucc j = 1 →
      a ≠ b → c = a ∨ c = b := by decide +kernel
  obtain ⟨q, eq⟩ := touch
  have xz := (erase_eq.mp eq).2
  have yz := (erase_eq.mp (same.symm.trans eq)).2
  rcases two (e p) (x p) (y p) (z p) (hx p) (hy p) (hz p) diff with h | h
  · left
    funext i
    by_cases hi : i = p
    · exact hi.symm ▸ h
    · exact (xz i hi).symm
  · right
    funext i
    by_cases hi : i = p
    · exact hi.symm ▸ h
    · exact (yz i hi).symm

private abbrev Rule (k : Nat) := Col k → Word k → Bool

/-- A true permanent bit saves the singleton, a false one saves the center. -/
private def mark (w : Word k) : Bool → Key k
  | true => .inl (plain w)
  | false => .inr w

private def Saved (a : Rule k) (d : Key k) : Prop :=
  ∃ w b, Permanent a w b ∧ mark w b = d

private theorem legal_mark (w : Word k) (b : Bool) : Legal (mark w b) := by
  cases b
  · exact True.intro
  · exact not_single w

private theorem mark_inj {w z : Word k} {b c : Bool} (h : mark w b = mark z c) : w = z := by
  cases b <;> cases c
  · exact Sum.inr.inj h
  · change (Sum.inr w : Key k) = Sum.inl (plain z) at h
    cases h
  · change (Sum.inl (plain w) : Key k) = Sum.inr z at h
    cases h
  · exact plain_inj (Sum.inl.inj h)

section Extraction

open Classical
variable {t : Fin m → Key k} {b : Fin m → Bool} {R : Fin m → Col k → Prop}

private def active (t : Fin m → Key k) (R : Fin m → Col k → Prop) : Rule k :=
  fun e w => decide (∃ i, t i = .inr w ∧ R i e)

private theorem used {w : Word k} {e : Col k} :
    active t R e w = true ↔ ∃ i, t i = .inr w ∧ R i e :=
  decide_eq_true_iff

-- A center's i-th letter is visible on an erasure elsewhere. This is
-- the sole reason that the extraction needs at least two coordinates.
private theorem visible (hk : 2 ≤ k) (h : Rectangles t b R) {e : Col k} {w : Word k}
    (u : active t R e w = true) : Inside e w := by
  obtain ⟨j, tj, rj⟩ := used.mp u
  intro i
  have alt : ∃ p : Fin k, i ≠ p := by
    by_cases hi : i.val = 0
    · refine ⟨⟨1, hk⟩, ?_⟩
      intro eq
      have bad : i.val = 1 := congrArg Fin.val eq
      omega
    · exact ⟨⟨0, by omega⟩, fun eq => hi (congrArg Fin.val eq)⟩
  obtain ⟨p, hp⟩ := alt
  have hr : Left (t j) (b j) (eraseAt w p) := by
    rw [tj]
    exact Or.inl ⟨p, rfl⟩
  have lit := h.2.1 _ e j hr rj i
  simpa only [eraseAt, ite_eq_right hp] using lit

private theorem switches (hk : 2 ≤ k) (h : Rectangles t b R) : Switch (active t R) := by
  intro e x y p hx hy diff off
  have same : eraseAt x p = eraseAt y p := erase_eq.mpr ⟨rfl, off⟩
  obtain ⟨i, li, ri, only⟩ := h.2.2 _ e (erase_lit hx p)
  have one : Single (eraseAt x p) := ⟨x, p, rfl⟩
  have center : ∃ z, t i = .inr z ∧ Erased (eraseAt x p) z := by
    cases eq : t i with
    | inl r =>
      have legal := h.1 i
      rw [eq] at li legal
      change eraseAt x p = r at li
      exact False.elim ((show ¬ Single r from legal) (li ▸ one))
    | inr z =>
      rw [eq] at li
      refine ⟨z, rfl, ?_⟩
      change Erased (eraseAt x p) z ∨ (b i = true ∧ eraseAt x p = plain z) at li
      exact li.resolve_right (fun bad => not_single z (bad.2 ▸ one))
  obtain ⟨z, tz, er⟩ := center
  have az : active t R e z = true := used.mpr ⟨i, tz, ri⟩
  have hit : active t R e x = true ∨ active t R e y = true := by
    rcases either_end hx hy (visible hk h az) diff same er with rfl | rfl
    · exact .inl az
    · exact .inr az
  have forced (v : Word k) (hv : Erased (eraseAt x p) v)
      (av : active t R e v = true) : t i = .inr v := by
    obtain ⟨j, tj, rj⟩ := used.mp av
    have lj : Left (t j) (b j) (eraseAt x p) := by rw [tj]; exact Or.inl hv
    rw [only j lj rj] at tj
    exact tj
  intro eq
  have ax : active t R e x = true := hit.elim id (fun ay => eq.trans ay)
  have ay := eq.symm.trans ax
  have idxy := (forced x ⟨p, rfl⟩ ax).symm.trans (forced y ⟨p, same⟩ ay)
  exact diff (congrFun (Sum.inr.inj idxy) p)

-- If a singleton is missing, the row must be ordinary and its own center
-- is active on every compatible column. No uniform attachment bit is assumed.
private theorem must_pay (h : Rectangles t b R) (d : Key k) (hd : Legal d)
    (cost : ¬ Saved (active t R) d) : ∃ i, t i = d := by
  apply Classical.byContradiction
  intro miss
  apply cost
  cases d with
  | inr w =>
    refine ⟨w, false, ?_, rfl⟩
    intro e _
    apply Bool.of_not_eq_true
    intro a
    obtain ⟨i, hi, _⟩ := used.mp a
    exact miss ⟨i, hi⟩
  | inl r =>
    change ¬ Single r at hd
    have serve (e : Col k) (lit : Lit r e) :
        ∃ w, r = plain w ∧ active t R e w = true := by
      obtain ⟨i, li, ri, _⟩ := h.2.2 r e lit
      cases eq : t i with
      | inl s =>
        rw [eq] at li
        change r = s at li
        exact False.elim (miss ⟨i, eq.trans (congrArg Sum.inl li.symm)⟩)
      | inr w =>
        rw [eq] at li
        change Erased r w ∨ (b i = true ∧ r = plain w) at li
        exact ⟨w, (li.resolve_left (fun er => hd ⟨w, er⟩)).2, used.mpr ⟨i, eq, ri⟩⟩
    have row : ∀ u : Fin 5, ∃ j : Fin 6, M u j = 1 := by decide +kernel
    obtain ⟨w, hw, _⟩ := serve (fun i => Classical.choose (row (r i)))
      (fun i => Classical.choose_spec (row (r i)))
    refine ⟨w, true, ?_, congrArg Sum.inl hw.symm⟩
    intro e he
    have lit : Lit r e := by rw [hw]; exact he
    obtain ⟨v, hv, av⟩ := serve e lit
    rw [plain_inj (hw.symm.trans hv)]
    exact av

end Extraction

/- Label counts without Mathlib. A cleaned list of keys pays once for a
   repeated center. No bound on the number of labels per center is used. -/
section Lists

open Classical
variable {α β γ : Type}

private def part (l : List α) (P : α → Prop) := l.filter fun x => decide (P x)

private theorem part_mem {l : List α} {P : α → Prop} {x : α} :
    x ∈ part l P ↔ x ∈ l ∧ P x := by
  simp only [part, List.mem_filter, decide_eq_true_iff]

private theorem part_nd {l : List α} (h : l.Nodup) (P : α → Prop) :
    (part l P).Nodup := List.Pairwise.filter _ h

private theorem split_size (l : List α) (P : α → Prop) :
    (part l P).length + (part l (fun x => ¬ P x)).length = l.length := by
  have h := (List.filter_append_perm (fun x => decide (P x)) l).length_eq
  rw [List.length_append] at h
  unfold part
  simpa only [decide_not] using h

private theorem get_inj {l : List α} (h : l.Nodup) {i j : Fin l.length}
    (eq : l.get i = l.get j) : i = j :=
  Fin.ext (h.eq_of_getElem_eq i.isLt j.isLt eq)

private theorem map_nd {l : List α} (h : l.Nodup) (f : α → β)
    (hin : ∀ x y, f x = f y → x = y) : (l.map f).Nodup :=
  List.Pairwise.map f (fun x y ne eq => ne (hin x y eq)) h

private def grid (s : List α) (t : List β) (f : α → β → γ) : List γ :=
  s.flatMap fun x => t.map (f x)

private theorem grid_mem {s : List α} {t : List β} {f : α → β → γ} {z : γ} :
    z ∈ grid s t f ↔ ∃ x ∈ s, ∃ y ∈ t, f x y = z := by
  simp only [grid, List.mem_flatMap, List.mem_map]

private theorem grid_nd {s : List α} {t : List β} (hs : s.Nodup) (ht : t.Nodup)
    (f : α → β → γ) (inj : ∀ x y u v, f x y = f u v → x = u ∧ y = v) :
    (grid s t f).Nodup := by
  unfold grid List.Nodup
  refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
  · exact fun x _ => map_nd ht (f x) (fun y v eq => (inj x y x v eq).2)
  · refine List.Pairwise.imp ?_ hs
    intro x u ne a ha b hb
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    exact fun eq => ne (inj x y u v eq).1

private theorem grid_len (s : List α) (t : List β) (f : α → β → γ) :
    (grid s t f).length = s.length * t.length := by
  induction s with
  | nil => simp [grid]
  | cons x s ih =>
    have step : grid (x :: s) t f = t.map (f x) ++ grid s t f := by
      unfold grid
      rw [List.flatMap_cons]
    rw [step, List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

private def push {q : Nat} (a : Fin q) (x : Fin k → Fin q) : Fin (k+1) → Fin q :=
  Fin.cases (motive := fun _ => Fin q) a x

private def words (q k : Nat) : List (Fin k → Fin q) :=
  Nat.rec (motive := fun n => List (Fin n → Fin q)) [fun i => Fin.elim0 i]
    (fun _ l => grid (List.finRange q) l push) k

private theorem catalogue (q k : Nat) : (words q k).Nodup ∧
    (∀ x, x ∈ words q k) ∧ (words q k).length = q^k := by
  induction k with
  | zero =>
    have e : words q 0 = [fun i => Fin.elim0 i] := rfl
    rw [e]
    refine ⟨by simp, ?_, rfl⟩
    exact fun x => List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    have e : words q (n+1) = grid (List.finRange q) (words q n) push := rfl
    rw [e]
    refine ⟨grid_nd (List.nodup_finRange _) ih.1 push ?_, ?_, ?_⟩
    · exact fun _ _ _ _ eq => ⟨congrFun eq 0, funext fun i => congrFun eq i.succ⟩
    · intro x
      refine grid_mem.mpr ⟨x 0, List.mem_finRange _, fun i => x i.succ, ih.2.1 _, ?_⟩
      apply funext
      exact Fin.forall_fin_succ.mpr ⟨rfl, fun _ => rfl⟩
    · rw [grid_len, List.length_finRange, ih.2.2, Nat.pow_succ, Nat.mul_comm]

-- Pair an erasure with its old letter. The pair determines the original
-- word AND the erased coordinate. Each once-erased row has four preimages.
private theorem single_count (hk : 2 ≤ k) :
    (part (words 5 k) Single).length = k * 4^(k-1) := by
  let code (p : Fin k) (w : Word k) := (eraseAt w p, w p)
  let once := part (words 5 k) Single
  let A := grid (List.finRange k) (words 4 k) code
  let B := grid once (List.finRange 4) Prod.mk
  have na : A.Nodup := by
    refine grid_nd (List.nodup_finRange _) (catalogue 4 k).1 code ?_
    intro p x q y eq
    obtain ⟨ep, off⟩ := erase_eq.mp (congrArg Prod.fst eq : eraseAt x p = eraseAt y q)
    subst q
    refine ⟨rfl, ?_⟩
    funext i
    by_cases hi : i = p
    · subst i
      exact congrArg Prod.snd eq
    · exact off i hi
  have nb : B.Nodup :=
    grid_nd (part_nd (catalogue 5 k).1 Single) (List.nodup_finRange _) Prod.mk
      (fun _ _ _ _ eq => ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩)
  have f : A ⊆ B := by
    intro z hz
    obtain ⟨p, _, w, _, rfl⟩ := grid_mem.mp hz
    exact grid_mem.mpr ⟨eraseAt w p, part_mem.mpr ⟨(catalogue 5 k).2.1 _, w, p, rfl⟩,
      w p, List.mem_finRange _, rfl⟩
  have g : B ⊆ A := by
    intro z hz
    obtain ⟨r, hr, a, _, rfl⟩ := grid_mem.mp hz
    obtain ⟨w, p, rfl⟩ := (part_mem.mp hr).2
    refine grid_mem.mpr ⟨p, List.mem_finRange _, write w p a, (catalogue 4 k).2.1 _, ?_⟩
    change (eraseAt (write w p a) p, write w p a p) = (eraseAt w p, a)
    rw [erase_write]
    simp [write]
  have eq := Nat.le_antisymm (nb.length_le_of_subset g) (na.length_le_of_subset f)
  change (grid once (List.finRange 4) Prod.mk).length =
    (grid (List.finRange k) (words 4 k) code).length at eq
  rw [grid_len, grid_len, List.length_finRange, List.length_finRange,
    (catalogue 4 k).2.2] at eq
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 4 by decide)
  change once.length * 4 = (k * 4^(k-1)) * 4
  have hsucc : (k-1).succ = k := by omega
  rw [eq, Nat.mul_assoc, ← Nat.pow_succ, hsucc]

private def keys (k : Nat) : List (Key k) :=
  (part (words 5 k) (fun r => ¬ Single r)).map Sum.inl ++ (words 4 k).map Sum.inr

private theorem keys_nd (k : Nat) : (keys k).Nodup := by
  unfold keys
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · exact map_nd (part_nd (catalogue 5 k).1 (fun r => ¬ Single r))
      (fun r => (Sum.inl r : Key k)) (fun _ _ eq => Sum.inl.inj eq)
  · exact map_nd (catalogue 4 k).1 (fun w => (Sum.inr w : Key k))
      (fun _ _ eq => Sum.inr.inj eq)
  intro x hx y hy
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hy
  exact fun e => nomatch e

private theorem keys_mem (d : Key k) : d ∈ keys k ↔ Legal d := by
  unfold keys
  rw [List.mem_append]
  cases d with
  | inl r =>
    constructor
    · rintro (u | u)
      · obtain ⟨s, hs, eq⟩ := List.mem_map.mp u
        have sr := Sum.inl.inj eq
        subst s
        exact (part_mem.mp hs).2
      · obtain ⟨_, _, eq⟩ := List.mem_map.mp u
        cases eq
    · intro h
      exact Or.inl (List.mem_map.mpr ⟨r, part_mem.mpr ⟨(catalogue 5 k).2.1 r, h⟩, rfl⟩)
  | inr w =>
    exact ⟨fun _ => True.intro, fun _ => Or.inr
      (List.mem_map.mpr ⟨w, (catalogue 4 k).2.1 w, rfl⟩)⟩

private theorem keys_size (hk : 2 ≤ k) :
    (keys k).length + k * 4^(k-1) = 5^k + 4^k := by
  have e := split_size (words 5 k) Single
  rw [single_count hk, (catalogue 5 k).2.2] at e
  unfold keys
  rw [List.length_append, List.length_map, List.length_map, (catalogue 4 k).2.2]
  omega

private def free (a : Rule k) := part (keys k) (Saved a)
private def paid (a : Rule k) := part (keys k) (fun d => ¬ Saved a d)

private theorem balance (hk : 2 ≤ k) (a : Rule k) :
    (paid a).length + (free a).length + k * 4^(k-1) = 5^k + 4^k := by
  rw [Nat.add_comm (paid a).length, show (free a).length + (paid a).length =
    (keys k).length from split_size _ (Saved a), keys_size hk]

private theorem due {a : Rule k} {d : Key k} :
    d ∈ paid a ↔ Legal d ∧ ¬ Saved a d := by
  rw [paid, part_mem, keys_mem]

private theorem paid_nd (a : Rule k) : (paid a).Nodup := part_nd (keys_nd k) _

end Lists

private theorem savings {a : Rule k} (sw : Switch a) : (free a).length ≤ 2^k := by
  let l := free a
  have offer (i : Fin l.length) : Saved a (l.get i) :=
    (part_mem.mp (List.get_mem l i)).2
  let v (i : Fin l.length) : Word k := Classical.choose (offer i)
  have fixed (i : Fin l.length) :
      ∃ b, Permanent a (v i) b ∧ mark (v i) b = l.get i :=
    Classical.choose_spec (offer i)
  refine WatsonBoxes.bound sw v ?_ ?_
  · intro i j eq
    obtain ⟨b, hb, hi⟩ := fixed i
    obtain ⟨c, hc, hj⟩ := fixed j
    rw [← eq] at hc hj
    obtain ⟨e, he, _⟩ := shared (v i) (v i)
    have bc := (hb e he).symm.trans (hc e he)
    have nd : l.Nodup := part_nd (keys_nd k) (Saved a)
    exact get_inj nd (hi.symm.trans ((congrArg (mark (v i)) bc).trans hj))
  · intro i
    obtain ⟨b, hb, _⟩ := fixed i
    exact ⟨b, hb⟩

/-- The lower bound charges each distinct necessary key to a physical
    label. It permits empty column masks, split centers and varying attachments. -/
theorem lower (hk : 2 ≤ k) (h : Restricted k m) :
    5^k + 4^k ≤ m + 2^k + k * 4^(k-1) := by
  obtain ⟨t, b, R, rect⟩ := h
  let a := active t R
  have sub : paid a ⊆ (List.finRange m).map t := by
    intro d hd
    obtain ⟨ok, cost⟩ := due.mp hd
    obtain ⟨i, hi⟩ := must_pay rect d ok cost
    exact List.mem_map.mpr ⟨i, List.mem_finRange _, hi⟩
  have charged := (paid_nd a).length_le_of_subset sub
  rw [List.length_map, List.length_finRange] at charged
  have saved : (free a).length ≤ 2^k := savings (switches hk rect)
  have total := balance hk a
  omega

private theorem all_discounts (k : Nat) :
    2^k ≤ (free (oddRule (k := k))).length := by
  obtain ⟨v, inj, image, _⟩ := WatsonTagged.sharp k
  let f (i : Fin (2^k)) := mark (v i) (oddThrees (v i))
  have nd := map_nd (List.nodup_finRange _) f
    (fun i j eq => inj i j (mark_inj eq))
  have sub : (List.finRange (2^k)).map f ⊆ free (oddRule (k := k)) := by
    intro d hd
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
    have fixed := permanentExtreme ((image (v i)).mpr ⟨i, rfl⟩)
    exact part_mem.mpr ⟨(keys_mem _).mpr (legal_mark (v i) (oddThrees (v i))),
      v i, oddThrees (v i), fixed, rfl⟩
  have le := nd.length_le_of_subset sub
  rw [List.length_map, List.length_finRange] at le
  exact le

section Construction

open Classical

-- A singleton for each unabsorbed ordinary row or higher row, and a full
-- star for each nonempty choice of columns. Attach exactly the always-on words.
private def attach (a : Rule k) : Key k → Bool
  | .inl _ => false
  | .inr w => decide (Permanent a w true)

private def columns (a : Rule k) : Key k → Col k → Prop
  | .inl r => Lit r
  | .inr w => fun e => a e w = true

private def Hit (a : Rule k) (r : Row k) (e : Col k) (d : Key k) : Prop :=
  d ∈ paid a ∧ Left d (attach a d) r ∧ columns a d e

variable {a : Rule k} {e : Col k} {r : Row k}

private def Safe (a : Rule k) := ∀ (e : Col k) (w : Word k), a e w = true → Inside e w

private theorem star_paid (safe : Safe a) {w : Word k} (on : a e w = true) :
    (.inr w : Key k) ∈ paid a := by
  refine due.mpr ⟨True.intro, ?_⟩
  rintro ⟨v, status, fixed, eq⟩
  cases status with
  | true =>
    change (Sum.inl (plain v) : Key k) = .inr w at eq
    cases eq
  | false =>
    have vw : v = w := Sum.inr.inj eq
    subst v
    exact Bool.false_ne_true ((fixed e (safe e w on)).symm.trans on)

private theorem one_hit (sw : Switch a) (safe : Safe a) (lit : Lit r e) :
    ∃ d, Hit a r e d := by
  by_cases one : Single r
  · obtain ⟨x, y, p, hx, hy, diff, ex, ey⟩ := pair one lit
    have ne := sw e x y p hx hy diff (erase_eq.mp (ex.symm.trans ey)).2
    by_cases on : a e x = true
    · exact ⟨.inr x, star_paid safe on, Or.inl ⟨p, ex⟩, on⟩
    · have ay : a e y = true := Bool.of_not_eq_false
        (fun off => ne ((Bool.of_not_eq_true on).trans off.symm))
      exact ⟨.inr y, star_paid safe ay, Or.inl ⟨p, ey⟩, ay⟩
  · by_cases saved : Saved a (.inl r)
    · obtain ⟨w, status, fixed, eq⟩ := saved
      cases status with
      | false =>
        change (Sum.inr w : Key k) = .inl r at eq
        cases eq
      | true =>
        have same : plain w = r := Sum.inl.inj eq
        subst r
        have on := fixed e lit
        have add : attach a (.inr w) = true := by
          unfold attach
          exact decide_eq_true fixed
        exact ⟨.inr w, star_paid safe on, Or.inr ⟨add, rfl⟩, on⟩
    · exact ⟨.inl r, due.mpr ⟨one, saved⟩, rfl, lit⟩

private theorem star_unique (sw : Switch a) (safe : Safe a) {x y : Word k}
    (u : Hit a r e (.inr x)) (v : Hit a r e (.inr y)) : x = y := by
  have ax : a e x = true := u.2.2
  have ay : a e y = true := v.2.2
  have side (w : Word k) (z : Hit a r e (.inr w)) : Erased r w ∨ r = plain w := by
    have h : Erased r w ∨ (attach a (.inr w) = true ∧ r = plain w) := z.2.1
    exact h.imp id (fun t => t.2)
  rcases side x u with ⟨p, hp⟩ | hx <;> rcases side y v with ⟨q, hq⟩ | hy
  · have same := (erase_eq.mp (hp.symm.trans hq)).2
    funext i
    by_cases hi : i = p
    · subst i
      apply Classical.byContradiction
      intro neq
      exact sw e x y p (safe _ _ ax) (safe _ _ ay) neq same (ax.trans ay.symm)
    · exact same i hi
  · exact False.elim (not_single y ⟨x, p, hy.symm.trans hp⟩)
  · exact False.elim (not_single x ⟨y, q, hx.symm.trans hq⟩)
  · exact plain_inj (hx.symm.trans hy)

private theorem no_overlap {s : Row k} {w : Word k}
    (u : Hit a r e (.inl s)) (v : Hit a r e (.inr w)) : False := by
  have rs : r = s := u.2.1
  have dueS := due.mp u.1
  have left : Erased r w ∨ (attach a (.inr w) = true ∧ r = plain w) := v.2.1
  rcases left with h | ⟨on, same⟩
  · exact (show ¬ Single s from dueS.1) ⟨w, rs ▸ h⟩
  · unfold attach at on
    exact dueS.2 ⟨w, true, of_decide_eq_true on, congrArg Sum.inl (same.symm.trans rs)⟩

private theorem unique_key (sw : Switch a) (safe : Safe a) {d d' : Key k}
    (u : Hit a r e d) (v : Hit a r e d') : d = d' := by
  cases d with
  | inl s =>
    cases d' with
    | inl t => exact congrArg Sum.inl ((show r = s from u.2.1).symm.trans v.2.1)
    | inr _ => exact False.elim (no_overlap u v)
  | inr _ =>
    cases d' with
    | inl _ => exact False.elim (no_overlap v u)
    | inr _ => exact congrArg Sum.inr (star_unique sw safe u v)

private theorem no_zero (safe : Safe a) (d : Key k)
    (l : Left d (attach a d) r) (c : columns a d e) : Lit r e := by
  cases d with
  | inl s =>
    change r = s at l
    subst r
    exact c
  | inr w =>
    have h := safe e w c
    change Erased r w ∨ (attach a (.inr w) = true ∧ r = plain w) at l
    rcases l with ⟨p, rfl⟩ | ⟨_, rfl⟩
    · exact erase_lit h p
    · exact h

private theorem realize (sw : Switch a) (safe : Safe a) :
    Restricted k (paid a).length := by
  let t := (paid a).get
  have mem (i) : t i ∈ paid a := List.get_mem _ i
  refine ⟨t, fun i => attach a (t i), fun i => columns a (t i), ?_, ?_, ?_⟩
  · exact fun i => (due.mp (mem i)).1
  · exact fun _ _ i => no_zero safe (t i)
  · intro x y h
    obtain ⟨d, hd⟩ := one_hit sw safe h
    obtain ⟨i, hi⟩ := List.get_of_mem hd.1
    have pick : Hit a x y (t i) := by
      change Hit a x y ((paid a).get i)
      rw [hi]
      exact hd
    refine ⟨i, pick.2.1, pick.2.2, ?_⟩
    intro j l c
    exact get_inj (paid_nd a) (unique_key sw safe ⟨mem j, l, c⟩ pick)

end Construction

/-- Exact attainment stated without any truncated subtraction. -/
theorem attain (hk : 2 ≤ k) :
    ∃ m, Restricted k m ∧ 5^k + 4^k = m + 2^k + k * 4^(k-1) := by
  let a : Rule k := oddRule
  have sw : Switch a := alternating k
  have disc : 2^k ≤ (free a).length := all_discounts k
  have paid_for := realize sw (fun _ _ h => WatsonBoxes.safe h)
  refine ⟨(paid a).length, paid_for, ?_⟩
  have le := lower hk paid_for
  have total := balance hk a
  omega

def budget (k : Nat) : Nat := 5^k + 4^k - (2^k + k * 4^(k-1))

theorem minimum (hk : 2 ≤ k) :
    Restricted k (budget k) ∧ ∀ m, Restricted k m → budget k ≤ m := by
  obtain ⟨n, h, en⟩ := attain hk
  have same : n = budget k := by
    unfold budget
    omega
  subst n
  refine ⟨h, ?_⟩
  intro m hm
  have le := lower hk hm
  unfold budget
  omega

theorem four : Restricted 4 609 ∧ ∀ m, Restricted 4 m → 609 ≤ m :=
  minimum (k := 4) (by decide)

theorem five : Restricted 5 2837 ∧ ∀ m, Restricted 5 m → 2837 ≤ m :=
  minimum (k := 5) (by decide)

end
end WatsonFull
