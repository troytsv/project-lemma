import Init

/-!
Small divisible arrays of faces. A row is stored by its distinct labels and
its natural multiplicity. Different entries for the same set add together.
Only the finite support is listed. The type of labels can be infinite.
-/

namespace SparsePacking

universe u

abbrev Rows (α : Type u) := List (List α × Nat)

variable {α : Type u} [DecidableEq α]

def degree : Rows α → List α → Nat
  | [], _ => 0
  | (T, w) :: E, I => (if I ⊆ T then w else 0) + degree E I

def Uniform (t : Nat) (E : Rows α) : Prop :=
  ∀ r ∈ E, r.1.Nodup ∧ r.1.length = t

def Divisible (t : Nat) (E : Rows α) : Prop :=
  ∀ I : List α, I.Nodup → I.length ≤ t → t + 1 - I.length ∣ degree E I

structure Profile (t m : Nat) (E : Rows α) : Prop where
  uniform : Uniform t E
  divisible : Divisible t E
  mass : degree E [] = (t + 1) * m

/-- Every deletion of one point has a supporting row of positive weight. -/
def Rim (E : Rows α) (B : List α) : Prop :=
  ∀ a ∈ B, 0 < degree E (B.erase a)

def Column (t : Nat) (E : Rows α) (B : List α) : Prop :=
  B.Nodup ∧ B.length = t + 1 ∧ Rim E B

/-- Target for the later iteration. Repetitions of blocks are intentional. -/
def Realizes (t m : Nat) (E : Rows α) (L : List (List α)) : Prop :=
  L.length = m ∧ (∀ B ∈ L, B.Nodup ∧ B.length = t + 1) ∧
  ∀ T : List α, T.Nodup → T.length = t →
    degree E T = degree (L.map fun B => (B, 1)) T

theorem degree_mono (E : Rows α) {I J : List α} (s : I ⊆ J) :
    degree E J ≤ degree E I := by
  induction E with
  | nil => exact Nat.le_refl _
  | cons r E ih =>
    obtain ⟨T, w⟩ := r
    simp only [degree]
    refine Nat.add_le_add ?_ ih
    by_cases hj : J ⊆ T
    · simp only [ite_eq_left hj, ite_eq_left (List.Subset.trans s hj), Nat.le_refl]
    · rw [ite_eq_right hj]
      exact Nat.zero_le _

theorem degree_perm (E : Rows α) {I J : List α} (p : I.Perm J) :
    degree E I = degree E J :=
  Nat.le_antisymm (degree_mono E p.symm.subset) (degree_mono E p.subset)

/-- Keep exactly the rows through x, deleting x from each retained row. -/
def link (x : α) : Rows α → Rows α
  | [] => []
  | (T, w) :: E =>
    if x ∈ T then (T.erase x, w) :: link x E else link x E

theorem degree_link (E : Rows α) (x : α) {I : List α} (hx : x ∉ I) :
    degree (link x E) I = degree E (x :: I) := by
  induction E with
  | nil => rfl
  | cons r E ih =>
    obtain ⟨T, w⟩ := r
    have sub : I ⊆ T.erase x ↔ I ⊆ T := by
      constructor
      · exact fun h => List.Subset.trans h List.erase_subset
      · intro h a ha
        have ne : a ≠ x := fun e => hx (e ▸ ha)
        exact (List.mem_erase_of_ne ne).mpr (h ha)
    by_cases h : x ∈ T <;> simp [link, degree, h, sub, ih]

private theorem link_rows {n : Nat} {E : Rows α} (h : Uniform (n + 1) E) (x : α) :
    ∀ r ∈ link x E, r.1.Nodup ∧ r.1.length = n ∧ x ∉ r.1 := by
  induction E with
  | nil => simp [link]
  | cons r E ih =>
    obtain ⟨T, w⟩ := r
    have ht : T.Nodup ∧ T.length = n + 1 := h (T,w) List.mem_cons_self
    have tail := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    by_cases hx : x ∈ T
    · rw [link, ite_eq_left hx]
      intro e he
      rcases List.mem_cons.mp he with he | he
      · subst e
        exact ⟨ht.1.erase x, by simp [List.length_erase_of_mem hx, ht.2],
          ht.1.not_mem_erase⟩
      · exact tail e he
    · rw [link, ite_eq_right hx]
      exact tail

private theorem outside {E : Rows α} {I : List α} {x : α}
    (h : ∀ r ∈ E, x ∉ r.1) (hx : x ∈ I) : degree E I = 0 := by
  induction E with
  | nil => rfl
  | cons r E ih =>
    obtain ⟨T, w⟩ := r
    have bad : ¬ I ⊆ T := fun sub => h (T, w) List.mem_cons_self (sub hx)
    rw [degree, ite_eq_right bad, Nat.zero_add]
    exact ih (fun e he => h e (List.mem_cons_of_mem _ he))

theorem link_rules {n : Nat} {E : Rows α} (hu : Uniform (n + 1) E)
    (hd : Divisible (n + 1) E) (x : α) :
    Uniform n (link x E) ∧ Divisible n (link x E) := by
  have rows := link_rows hu x
  refine ⟨fun e he => ⟨(rows e he).1, (rows e he).2.1⟩, ?_⟩
  intro I hi len
  by_cases hx : x ∈ I
  · have zero : degree (link x E) I = 0 :=
      outside (fun e he => (rows e he).2.2) hx
    rw [zero]
    exact Nat.dvd_zero _
  · rw [degree_link E x hx]
    have a := hd (x :: I) (List.nodup_cons.mpr ⟨hx, hi⟩)
      (by rw [List.length_cons]; omega)
    have shift : n + 1 + 1 - (x :: I).length = n + 1 - I.length := by
      rw [List.length_cons]
      omega
    rw [shift] at a
    exact a

private theorem rim_link {F : List α} {E : Rows α} {x : α}
    (nd : F.Nodup) (rim : Rim E F) (hx : x ∈ F) :
    Rim (link x E) (F.erase x) := by
  intro y hy
  obtain ⟨ne, hyF⟩ := nd.mem_erase_iff.mp hy
  have hx' : x ∈ F.erase y := (List.mem_erase_of_ne ne.symm).mpr hx
  rw [List.erase_comm x y,
    degree_link E x (I := (F.erase y).erase x) (nd.erase y).not_mem_erase,
    degree_perm E (List.perm_cons_erase hx').symm]
  exact rim y hyF

/- Count incidences with F, first by labels, then by rows. -/
private def incidences (E : Rows α) : List α → Nat
  | [] => 0
  | x :: F => degree E [x] + incidences E F

private theorem incidences_ge (E : Rows α) (F : List α) (k : Nat)
    (lower : ∀ x ∈ F, k ≤ degree E [x]) : F.length * k ≤ incidences E F := by
  induction F with
  | nil => simp [incidences]
  | cons x F ih =>
    rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm (F.length * k) k,
      incidences]
    exact Nat.add_le_add (lower x List.mem_cons_self)
      (ih (fun y hy => lower y (List.mem_cons_of_mem x hy)))

private theorem add_row (E : Rows α) (F T : List α) (w : Nat) :
    incidences ((T,w) :: E) F =
      F.countP (fun x => decide (x ∈ T)) * w + incidences E F := by
  induction F with
  | nil => simp [incidences]
  | cons x F ih =>
    by_cases h : x ∈ T <;>
      simp [incidences, degree, ih, h, Nat.add_mul,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

private theorem incidences_le (E : Rows α) (F : List α) (absent : degree E F = 0) :
    incidences E F ≤ (F.length - 1) * degree E [] := by
  induction E with
  | nil =>
    clear absent
    have empty : incidences ([] : Rows α) F = 0 := by
      induction F with
      | nil => rfl
      | cons x F ih => simp [incidences, degree, ih]
    rw [empty]
    exact Nat.zero_le _
  | cons r E ih =>
    obtain ⟨T, w⟩ := r
    rw [degree] at absent
    rw [add_row, degree, ite_eq_left (List.nil_subset T), Nat.mul_add]
    refine Nat.add_le_add ?_ (ih (by omega))
    by_cases h : F ⊆ T
    · rw [ite_eq_left h] at absent
      have hz : w = 0 := by omega
      simp [hz]
    · apply Nat.mul_le_mul_right
      have weak := List.countP_le_length (l := F) (p := fun x => decide (x ∈ T))
      have ne : F.countP (fun x => decide (x ∈ T)) ≠ F.length := by
        intro eq
        apply h
        intro a ha
        exact of_decide_eq_true (List.countP_eq_length.mp eq a ha)
      omega

/-- This bound also applies to a set of heavy labels, without a rim assumption. -/
theorem missing_capacity (E : Rows α) (F : List α) (k : Nat)
    (lower : ∀ x ∈ F, k ≤ degree E [x]) (absent : degree E F = 0) :
    F.length * k ≤ (F.length - 1) * degree E [] :=
  Nat.le_trans (incidences_ge E F k lower) (incidences_le E F absent)

private theorem round_mass (n q : Nat) (sq : n * n ≤ q) (dvd : n + 1 ∣ q) :
    (n + 1) * n ≤ q := by
  obtain ⟨m, rfl⟩ := dvd
  apply Nat.mul_le_mul_left
  by_cases h : n ≤ m
  · exact h
  · have bad := Nat.mul_le_mul_left (n + 1) (show m + 1 ≤ n by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul n 1 n, Nat.one_mul] at bad
    omega

/-- If a face is missing but all its one-point deletions occur, there are
at least t(t+1) row occurrences. The degrees are those of the original array. -/
theorem missing_face (t : Nat) (E : Rows α) (F : List α)
    (hu : Uniform t E) (hd : Divisible t E)
    (nd : F.Nodup) (len : F.length = t) (rim : Rim E F) (absent : degree E F = 0) :
    (t + 1) * t ≤ degree E [] := by
  induction t generalizing E F with
  | zero => simp
  | succ n ih =>
    apply round_mass
    · by_cases h : n = 0
      · subst n
        obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (l := F) (by omega)
        have he : F.erase x = [] := List.eq_nil_of_length_eq_zero (by
          rw [List.length_erase_of_mem hx]
          omega)
        have a := rim x hx
        rw [he] at a
        exact a
      · have lower : ∀ x ∈ F, (n + 1) * n ≤ degree E [x] := by
          intro x hx
          obtain ⟨u, d⟩ := link_rules hu hd x
          have sz : (F.erase x).length = n := by
            rw [List.length_erase_of_mem hx]
            omega
          have miss : degree (link x E) (F.erase x) = 0 := by
            rw [degree_link E x (I := F.erase x) nd.not_mem_erase,
              degree_perm E (List.perm_cons_erase hx).symm]
            exact absent
          have a := ih (link x E) (F.erase x) u d (nd.erase x) sz
            (rim_link nd rim hx) miss
          rw [degree_link E x (I := []) (by simp)] at a
          exact a
        have count := missing_capacity E F _ lower absent
        rw [len, Nat.succ_sub_one, ← Nat.mul_assoc, Nat.mul_comm n (degree E [])] at count
        exact Nat.le_of_mul_le_mul_right count (Nat.pos_of_ne_zero h)
    · exact hd [] List.nodup_nil (Nat.zero_le _)

theorem force_face {t m : Nat} {E : Rows α} {F : List α}
    (p : Profile t m E) (small : m < t)
    (nd : F.Nodup) (len : F.length = t) (rim : Rim E F) : 0 < degree E F := by
  apply Nat.pos_of_ne_zero
  intro miss
  have h := missing_face t E F p.uniform p.divisible nd len rim miss
  rw [p.mass] at h
  exact Nat.not_le_of_lt small (Nat.le_of_mul_le_mul_left h (Nat.succ_pos _))

/-- A supported column in a link lifts to a supported column of the original
array. The only possibly missing face is the one opposite x. -/
theorem lift_column {t m : Nat} {E : Rows α} {F : List α} {x : α}
    (p : Profile t m E) (small : m < t) (nd : F.Nodup) (len : F.length = t)
    (fresh : x ∉ F) (rim : Rim (link x E) F) : Column t E (x :: F) := by
  have through : ∀ a ∈ F, 0 < degree E (x :: F.erase a) := by
    intro a ha
    have h := rim a ha
    have hxa : x ∉ F.erase a := fun hx => fresh (List.mem_of_mem_erase hx)
    rw [degree_link E x hxa] at h
    exact h
  refine ⟨List.nodup_cons.mpr ⟨fresh, nd⟩, by simp [len], ?_⟩
  intro a ha
  rcases List.mem_cons.mp ha with e | ha
  · subst a
    rw [List.erase_cons_head]
    exact force_face p small nd len (fun y hy =>
      Nat.lt_of_lt_of_le (through y hy) (degree_mono E (List.subset_cons_self x _)))
  · have ne : x ≠ a := fun e => fresh (e.symm ▸ ha)
    rw [List.erase_cons_tail (a := a) (b := x) (by simpa using ne)]
    exact through a ha

/-- The light-vertex branch of induction on m. The recursive request is only
for the actual link and a single supported column there. -/
theorem light_step {n m d : Nat} {E : Rows α} (x : α)
    (p : Profile (n + 1) m E) (small : m < n + 1)
    (mass : degree E [x] = (n + 1) * d) (pos : 0 < d) (lt : d < m)
    (step : Profile n d (link x E) → d < n → ∃ F, Column n (link x E) F) :
    ∃ B, x ∈ B ∧ Column (n + 1) E B := by
  obtain ⟨hu, hd⟩ := link_rules p.uniform p.divisible x
  have hm : degree (link x E) [] = (n + 1) * d := by
    rw [degree_link E x (I := []) (by simp)]
    exact mass
  obtain ⟨F, nd, len, rim⟩ := step ⟨hu, hd, hm⟩ (by omega)
  have fresh : x ∉ F := by
    intro hx
    have left : 0 < (F.erase x).length := by
      rw [List.length_erase_of_mem hx]
      omega
    obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos left
    obtain ⟨ne, hyF⟩ := nd.mem_erase_iff.mp hy
    have hxy : x ∈ F.erase y := (List.mem_erase_of_ne ne.symm).mpr hx
    have hz : degree (link x E) (F.erase y) = 0 :=
      outside (fun r hr => (link_rows p.uniform x r hr).2.2) hxy
    exact Nat.ne_of_gt (rim y hyF) hz
  exact ⟨x :: F, List.mem_cons_self, lift_column p small nd len fresh rim⟩

end SparsePacking
