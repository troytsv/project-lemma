import PentadLayers

namespace Design16.PentadDegree

open Finset

/-- Number of rows containing a given column. -/
def incidence {n : ℕ} (rows : Fin n → Finset (Fin 7)) (j : Fin 7) : ℕ :=
  (univ.filter fun i => j ∈ rows i).card

/-- Count a column weight once for every incidence, first by rows, then by columns. -/
theorem exchange {n : ℕ} (rows : Fin n → Finset (Fin 7)) (w : Fin 7 → ℕ) :
    (∑ i, ∑ j ∈ rows i, w j) = ∑ j, incidence rows j * w j := by
  classical
  calc
    _ = ∑ i, ∑ j : Fin 7, if j ∈ rows i then w j else 0 := by
      congr 1
      ext i
      simp
    _ = ∑ j, ∑ i, if j ∈ rows i then w j else 0 := sum_comm
    _ = _ := by
      congr 1
      ext j
      simp [← sum_filter, incidence]

def population (m : Fin 7 → ℕ) (k : ℕ) : ℕ := (univ.filter (fun j => m j = k)).card

theorem count_levels (m : Fin 7 → ℕ) (bound : ∀ j, m j ≤ 4) (w : ℕ → ℕ) :
    (∑ j, w (m j)) = ∑ k ∈ range 5, population m k * w k := by
  classical
  symm
  calc
    _ = ∑ k ∈ range 5, ∑ j : Fin 7, if m j = k then w k else 0 := by
      apply sum_congr rfl
      intro k _
      simp [← sum_filter, population]
    _ = ∑ j : Fin 7, ∑ k ∈ range 5, if m j = k then w k else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      have hm : m j ∈ range 5 := mem_range.mpr (by have := bound j; omega)
      simp [hm]

/-- Seven columns carry 18 marked incidences. Every marked row has load at
least nine and every unmarked pair has load at least three. -/
theorem column_moments (marks : Fin 6 → Finset (Fin 7)) (others : Fin 5 → Finset (Fin 7))
    (three : ∀ i, (marks i).card = 3)
    (four : ∀ j, incidence marks j + incidence others j = 4)
    (markedLoad : ∀ i, 9 ≤ ∑ j ∈ marks i, incidence marks j)
    (pairLoad : ∀ e, 3 ≤ ∑ j ∈ others e, incidence marks j) :
    (∑ j, incidence marks j) = 18 ∧
      54 ≤ (∑ j, incidence marks j * incidence marks j) ∧
      15 ≤ (∑ j, (4 - incidence marks j) * incidence marks j) := by
  have total := exchange marks (fun _ => 1)
  have marked := exchange marks (incidence marks)
  have pairs := exchange others (incidence marks)
  have lm := sum_le_sum (s := (univ : Finset (Fin 6))) (fun i _ => markedLoad i)
  have lp := sum_le_sum (s := (univ : Finset (Fin 5))) (fun e _ => pairLoad e)
  have rest (j : Fin 7) : incidence others j = 4 - incidence marks j := by
    have := four j
    omega
  simp [three] at total
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at lm lp
  rw [marked] at lm
  rw [pairs] at lp
  simp_rw [rest] at lp
  exact ⟨total.symm, lm, lp⟩

/-- The five possible marked-degree histograms, in degree order 0,1,2,3,4. -/
theorem possible_profiles (a b c d e : ℕ)
    (cols : a+b+c+d+e=7) (marks : b+2*c+3*d+4*e=18)
    (markedLoad : 54 ≤ b+4*c+9*d+16*e) (pairLoad : 15 ≤ 3*b+4*c+3*d) :
    (a=0 ∧ b=1 ∧ c=3 ∧ d=1 ∧ e=2) ∨
    (a=0 ∧ b=2 ∧ c=0 ∧ d=4 ∧ e=1) ∨
    (a=1 ∧ b=0 ∧ c=0 ∧ d=6 ∧ e=0) ∨
    (a=0 ∧ b=2 ∧ c=1 ∧ d=2 ∧ e=2) ∨
    (a=1 ∧ b=0 ∧ c=1 ∧ d=4 ∧ e=1) := by
  have hT : c+3*d+6*e=18 ∨ c+3*d+6*e=19 := by omega
  rcases hT with t | t
  · have key : 3*a+b+e=3 := by omega
    by_cases az : a=0
    · have bs : b=1 ∨ b=2 := by omega
      rcases bs with bs | bs
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
  · have key : 3*a+b+e=4 := by omega
    by_cases az : a=0
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))

private theorem exact_marked_load (marks : Fin 6 → Finset (Fin 7))
    (lower : ∀ i, 9 ≤ ∑ j ∈ marks i, incidence marks j)
    (total : (∑ j, incidence marks j * incidence marks j) = 54) :
    ∀ i, (∑ j ∈ marks i, incidence marks j) = 9 := by
  have eq : (∑ _ : Fin 6, (9 : ℕ)) = ∑ i, ∑ j ∈ marks i, incidence marks j := by
    rw [exchange, total]
    decide
  have h := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => lower i)).mp eq
  exact fun i => (h i (mem_univ i)).symm

private theorem small_marked_columns (marks : Fin 6 → Finset (Fin 7))
    (three : ∀ i, (marks i).card = 3) (bounded : ∀ j, incidence marks j ≤ 4)
    (load : ∀ i, (∑ j ∈ marks i, incidence marks j) = 9) :
    population (incidence marks) 1 + 2 * population (incidence marks) 2 ≤ 6 := by
  let m := incidence marks
  let w (j : Fin 7) := if m j ≤ 2 then 1 else 0
  have perColumn (j : Fin 7) : m j + 2 * w j ≤ 4 := by
    have := bounded j
    dsimp [w, m]
    split <;> omega
  have perRow (i : Fin 6) : (∑ j ∈ marks i, w j) ≤ 1 := by
    have h := sum_le_sum (s := marks i) (fun j _ => perColumn j)
    simp only [sum_add_distrib, ← mul_sum, sum_const, three, smul_eq_mul] at h
    have hl : (∑ j ∈ marks i, m j) = 9 := load i
    omega
  have six := sum_le_sum (s := univ) (fun i _ => perRow i)
  rw [exchange] at six
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at six
  have levels := count_levels m bounded (fun k => k * (if k ≤ 2 then 1 else 0))
  change (∑ j, m j * (if m j ≤ 2 then 1 else 0)) ≤ 6 at six
  rw [levels] at six
  norm_num [sum_range_succ] at six
  change population m 1 + 2 * population m 2 ≤ 6
  omega

private theorem one_needs_two_fours (marks : Fin 6 → Finset (Fin 7))
    (three : ∀ i, (marks i).card = 3) (bounded : ∀ j, incidence marks j ≤ 4)
    (load : ∀ i, (∑ j ∈ marks i, incidence marks j) = 9)
    (one : 0 < population (incidence marks) 1) : 2 ≤ population (incidence marks) 4 := by
  let m := incidence marks
  obtain ⟨u, hu⟩ := card_pos.mp one
  have hu1 : m u = 1 := (mem_filter.mp hu).2
  have ex : 0 < (univ.filter fun i => u ∈ marks i).card := by
    change 0 < m u
    omega
  obtain ⟨i, hi⟩ := card_pos.mp ex
  have mem := (mem_filter.mp hi).2
  have bound (j : Fin 7) : m j + 2 * (if m j = 1 then 1 else 0) ≤
      3 + (if m j = 4 then 1 else 0) := by
    have hj : m j ≤ 4 := bounded j
    split <;> split <;> omega
  have h := sum_le_sum (s := marks i) (fun j _ => bound j)
  simp only [sum_add_distrib, ← mul_sum, ← card_filter, sum_const, three, smul_eq_mul] at h
  have h1 : 0 < ((marks i).filter (fun j => m j = 1)).card :=
    card_pos.mpr ⟨u, mem_filter.mpr ⟨mem, hu1⟩⟩
  have h4 : ((marks i).filter (fun j => m j = 4)).card ≤ population m 4 :=
    card_le_card (by intro j hj; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
  have hl : (∑ j ∈ marks i, m j) = 9 := load i
  change 2 ≤ population m 4
  omega

/-- A set of columns in which no unmarked row can have both ends needs at most
five unmarked incidences. -/
private theorem cut_bound (others : Fin 5 → Finset (Fin 7)) (m : Fin 7 → ℕ)
    (two : ∀ e, (others e).card = 2)
    (loads : ∀ e, 3 ≤ ∑ j ∈ others e, m j) (I : Finset (Fin 7))
    (poor : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → m u + m v < 3) :
    (∑ j ∈ I, incidence others j) ≤ 5 := by
  let w (j : Fin 7) := if j ∈ I then 1 else 0
  have h (e : Fin 5) : (∑ j ∈ others e, w j) ≤ 1 := by
    obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp (two e)
    have hl := loads e
    simp [eq, ne] at hl
    rw [eq]
    by_cases hu : u ∈ I
    · by_cases hv : v ∈ I
      · have := poor u hu v hv ne
        omega
      · simp [w, hu, hv]
    · by_cases hv : v ∈ I <;> simp [w, hu, hv]
  have bound := sum_le_sum (s := univ) (fun e _ => h e)
  rw [exchange] at bound
  simpa [w, mul_ite, ← sum_filter] using bound

/-- The prescribed overlap of a marked row with itself, its mate, or a nonmate. -/
def demand (p q : Fin 6) : ℕ :=
  if p = q then 3 else if p.val / 2 = q.val / 2 then 2 else 1

theorem overlap_exchange (marks : Fin 6 → Finset (Fin 7)) (p : Fin 6) :
    (∑ q, (marks q ∩ marks p).card) = ∑ j ∈ marks p, incidence marks j := by
  have h := exchange marks (fun j => if j ∈ marks p then 1 else 0)
  simpa [mul_ite, ← sum_filter] using h

private theorem demand_total : ∀ p : Fin 6, (∑ q, demand p q) = 9 := by decide +kernel

private theorem regular_census (marks : Fin 6 → Finset (Fin 7))
    (others : Fin 5 → Finset (Fin 7)) (three : ∀ i, (marks i).card = 3)
    (two : ∀ e, (others e).card = 2) (four : ∀ j, incidence marks j + incidence others j = 4)
    (markedLoad : ∀ i, 9 ≤ ∑ j ∈ marks i, incidence marks j)
    (pairLoad : ∀ e, 3 ≤ ∑ j ∈ others e, incidence marks j) :
    let x := population (incidence marks)
    x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 6 ∧ x 4 = 0 := by
  let m := incidence marks
  let x := population m
  have cap (j : Fin 7) : m j ≤ 4 := by have := four j; change incidence marks j ≤ 4; omega
  have available (j : Fin 7) : incidence others j = 4 - m j := by
    have := four j
    change incidence others j = 4 - incidence marks j
    omega
  obtain ⟨total, high, low⟩ := column_moments marks others three four markedLoad pairLoad
  have cols := count_levels m cap (fun _ => 1)
  have mark := count_levels m cap id
  have sq := count_levels m cap (fun k => k*k)
  have prod := count_levels m cap (fun k => (4-k)*k)
  norm_num [sum_range_succ] at cols mark sq prod
  change (∑ j, m j) = 18 at total
  change 54 ≤ ∑ j, m j * m j at high
  change 15 ≤ ∑ j, (4 - m j) * m j at low
  have hc : x 0+x 1+x 2+x 3+x 4=7 := by dsimp [x]; omega
  have hm : x 1+2*x 2+3*x 3+4*x 4=18 := by dsimp [x]; omega
  have hs : (∑ j, m j*m j) = x 1+4*x 2+9*x 3+16*x 4 := by dsimp [x]; omega
  have hr : 15 ≤ 3*x 1+4*x 2+3*x 3 := by dsimp [x]; omega
  have cases := possible_profiles _ _ _ _ _ hc hm (hs ▸ high) hr
  change x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 6 ∧ x 4 = 0
  rcases cases with h | h | h | h | h
  · obtain ⟨_,b,c,d,e⟩ := h
    have exactLoad := exact_marked_load marks markedLoad (by change (∑ j, m j*m j) = 54; omega)
    have lim := small_marked_columns marks three cap exactLoad
    change x 1 + 2*x 2 ≤ 6 at lim
    omega
  · obtain ⟨_,b,c,d,e⟩ := h
    have exactLoad := exact_marked_load marks markedLoad (by change (∑ j, m j*m j) = 54; omega)
    have lim := one_needs_two_fours marks three cap exactLoad (by change 0 < x 1; omega)
    change 2 ≤ x 4 at lim
    omega
  · exact h
  · obtain ⟨a,b,_,_,_⟩ := h
    let I := univ.filter fun j => m j ≤ 1
    have cut := cut_bound others m two pairLoad I (by
      intro u hu v hv _
      have h1 := (mem_filter.mp hu).2
      have h2 := (mem_filter.mp hv).2
      change m u ≤ 1 at h1
      change m v ≤ 1 at h2
      omega)
    dsimp [I] at cut
    simp_rw [available] at cut
    rw [sum_filter] at cut
    have l := count_levels m cap (fun k => if k ≤ 1 then 4-k else 0)
    rw [l] at cut
    norm_num [sum_range_succ] at cut
    change population m 0 = 0 at a
    change population m 1 = 2 at b
    omega
  · obtain ⟨a,_,c,_,_⟩ := h
    have posa : 0 < x 0 := by omega
    have posc : 0 < x 2 := by omega
    obtain ⟨u,hu⟩ := card_pos.mp posa
    obtain ⟨v,hv⟩ := card_pos.mp posc
    have mu : m u = 0 := (mem_filter.mp hu).2
    have mv : m v = 2 := (mem_filter.mp hv).2
    have ne : u ≠ v := fun eq => by subst v; omega
    have cut := cut_bound others m two pairLoad {u,v} (by
      intro i hi j hj hn
      simp only [mem_insert, mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> omega)
    simp [ne, available, mu, mv] at cut

/-- The two local row restrictions force one empty marked column, six columns
of marked degree three, and the least possible intersection of every marked pair. -/
theorem regular_and_exact (marks : Fin 6 → Finset (Fin 7)) (others : Fin 5 → Finset (Fin 7))
    (three : ∀ i, (marks i).card = 3) (two : ∀ e, (others e).card = 2)
    (four : ∀ j, incidence marks j + incidence others j = 4)
    (overlaps : ∀ p q, demand p q ≤ (marks q ∩ marks p).card)
    (pairLoad : ∀ e, 3 ≤ ∑ j ∈ others e, incidence marks j) :
    ∃ z, incidence marks z = 0 ∧ (∀ j, j ≠ z → incidence marks j = 3) ∧
      ∀ p q, (marks q ∩ marks p).card = demand p q := by
  have markedLoad (p : Fin 6) : 9 ≤ ∑ j ∈ marks p, incidence marks j := by
    rw [← overlap_exchange, ← demand_total p]
    exact sum_le_sum (fun q _ => overlaps p q)
  obtain ⟨h0,h1,h2,_,h4⟩ := regular_census marks others three two four markedLoad pairLoad
  obtain ⟨z, hz⟩ := card_eq_one.mp h0
  have memz : z ∈ univ.filter (fun j => incidence marks j = 0) := by rw [hz]; simp
  have mz : incidence marks z = 0 := (mem_filter.mp memz).2
  have only (j : Fin 7) (ne : j ≠ z) : incidence marks j = 3 := by
    have cap : incidence marks j ≤ 4 := by have := four j; omega
    have nonzero : incidence marks j ≠ 0 := by
      intro hj
      have hm : j ∈ univ.filter (fun k => incidence marks k = 0) := mem_filter.mpr ⟨mem_univ j,hj⟩
      rw [hz] at hm
      exact ne (mem_singleton.mp hm)
    have present (k : ℕ) (eq : incidence marks j = k) : 0 < population (incidence marks) k :=
      card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j,eq⟩⟩
    have no1 : incidence marks j ≠ 1 := fun eq => by have := present 1 eq; omega
    have no2 : incidence marks j ≠ 2 := fun eq => by have := present 2 eq; omega
    have no4 : incidence marks j ≠ 4 := fun eq => by have := present 4 eq; omega
    omega
  refine ⟨z, mz, only, ?_⟩
  intro p
  have markRow (j : Fin 7) (hj : j ∈ marks p) : incidence marks j = 3 := by
    apply only
    rintro rfl
    have pos : 0 < incidence marks j := card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_univ p,hj⟩⟩
    omega
  have eq : (∑ q, demand p q) = ∑ q, (marks q ∩ marks p).card := by
    rw [demand_total, overlap_exchange, sum_congr rfl markRow]
    simp [three]
  have allEq := (sum_eq_sum_iff_of_le (s := univ) (fun q _ => overlaps p q)).mp eq
  exact fun q => (allEq q (mem_univ q)).symm

end Design16.PentadDegree
