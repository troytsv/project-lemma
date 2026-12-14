module

public import Mills018.Completion.Band27

@[expose] public section

open Finset
namespace Mills018.Threshold.End27

def covers (v k b : ℕ) : Prop :=
  ∃ B : Fin b → Finset (Fin v), (∀ i, (B i).card = k) ∧
    ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i

private theorem at_least {v k b : ℕ} (hk : 7 ≤ k) (lo : 13*k < 4*v) (h : covers v k b) :
    14 ≤ b := by
  obtain ⟨B,sz,cover⟩ := h
  let star (x : Fin v) := univ.filter fun i => x ∈ B i
  have floor (x) : 4 ≤ (star x).card := by
    have sub : (univ : Finset (Fin v)).erase x ⊆ (star x).biUnion B := by
      intro y hy
      obtain ⟨i,hx,hiy⟩ := cover x y (mem_erase.mp hy).1.symm
      exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,hx⟩,hiy⟩
    have le := (card_le_card sub).trans card_biUnion_le
    simp only [card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin,sz,sum_const,
      smul_eq_mul] at le
    by_contra! bad
    have := Nat.mul_le_mul_right k (show (star x).card ≤ 3 by omega)
    omega
  have tally : (∑ x, (star x).card) = b*k := by
    calc
      _ = ∑ x, ∑ i, if x ∈ B i then 1 else 0 := by simp [star]
      _ = _ := by rw [sum_comm]; simp [sz]
  have low := sum_le_sum (s := univ) fun x _ => floor x
  rw [tally,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at low
  by_contra! bad
  have := Nat.mul_le_mul_right k (show b ≤ 13 by omega)
  omega

private theorem restrict {v k n : ℕ} (kv : k ≤ v) (vn : v ≤ n) (h : Admits k n) :
    ∃ b, b ≤ 14 ∧ covers v k b := by
  obtain ⟨b,few,B,sz,cover⟩ := h
  let f : Fin v ↪ Fin n := Fin.castLEEmb vn
  let R (i : Fin b) := univ.filter fun x => f x ∈ B i
  have bound (i) : (R i).card ≤ k := by
    have sub : (R i).map f ⊆ B i := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      exact (mem_filter.mp hx).2
    have h := card_le_card sub
    rw [card_map] at h
    exact h.trans (sz i)
  have enough : k ≤ Fintype.card (Fin v) := by simpa using kv
  choose D incl eq using fun i => (R i).exists_superset_card_eq (bound i) enough
  refine ⟨b,few,D,eq,?_⟩
  intro x y ne
  obtain ⟨i,hx,hy⟩ := cover (f x) (f y) (f.injective.ne ne)
  exact ⟨i,incl i (mem_filter.mpr ⟨mem_univ x,hx⟩),incl i (mem_filter.mpr ⟨mem_univ y,hy⟩)⟩

/- The two exceptional upper constructions are due to Jan de Heer
and Steve Muir. Data from D. M. Gordon, La Jolla Coverings Repository
v1.2.1, doi:10.5281/zenodo.24119701 (CC BY 4.0). The original point
labels have been grouped by their block incidence masks. -/
private theorem recorded {v k m : ℕ} (masks n : Fin m → ℕ)
    (hm : (∑ a, n a) = v)
    (hc : ∀ j : Fin 15, (∑ a ∈ univ.filter (fun a => (masks a).testBit j.val), n a) = k)
    (meet : ∀ a b, ∃ j : Fin 15, (masks a).testBit j.val = true ∧
        (masks b).testBit j.val = true) :
    covers v k 15 := by
  let X := Σ a : Fin m, Fin (n a)
  have pop : Fintype.card X = Fintype.card (Fin v) := by simpa [X] using hm
  let g : X ≃ Fin v := Fintype.equivOfCardEq pop
  let column (j : Fin 15) := univ.filter (fun a => (masks a).testBit j.val)
  let part (j : Fin 15) := (column j).sigma fun a => (univ : Finset (Fin (n a)))
  refine ⟨fun j => (part j).map g.toEmbedding,?_,?_⟩
  · intro j
    rw [card_map]
    simpa [X,part,column,card_sigma] using hc j
  intro x y _
  obtain ⟨j,hx,hy⟩ := meet (g.symm x).1 (g.symm y).1
  refine ⟨j,mem_map.mpr ⟨g.symm x,?_,g.apply_symm_apply x⟩,
      mem_map.mpr ⟨g.symm y,?_,g.apply_symm_apply y⟩⟩
  · simpa [X,part,mem_sigma,column] using hx
  · simpa [X,part,mem_sigma,column] using hy

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem old_16 : covers 53 16 15 :=
  recorded (m := 21) ![15,113,402,840,1864,2342,3713,4264,4628,6436,7234,9508,12355,12482,12866,13378,16580,16930,19544,20737,26648] ![3,3,3,2,1,1,6,3,3,1,1,5,1,1,1,2,3,3,1,3,6] (by decide) (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem old_25 : covers 83 25 15 :=
  recorded (m := 24) ![31,417,481,610,1232,2380,2396,3585,4880,6274,8215,10564,10568,13348,13352,13864,17036,17666,18480,20545,24963,25220,25224,27268] ![6,4,1,5,5,2,1,5,5,5,3,2,4,5,4,1,4,5,5,5,1,1,3,1] (by decide) (by decide) (by decide)

private theorem upperStrip {k v : ℕ} (hk : 13 ≤ k) (lo : target k < v) (hi : 3*v ≤ 10*k) :
    IsLeast {b : ℕ | covers v k b} 15 := by
  by_cases fit : v ≤ top k
  · exact exact_strip hk lo fit
  refine ⟨?_,?_⟩
  · unfold top at fit
    split at fit
    · rcases ‹k = 16 ∨ k = 25› with rfl|rfl
      · have eq : v = 53 := by omega
        exact eq.symm ▸ old_16
      · have eq : v = 83 := by omega
        exact eq.symm ▸ old_25
    omega
  rintro b ⟨B,sz,h⟩
  by_contra! few
  exact (not_lt_of_ge ((maximum_7 (by omega : 7 ≤ k)).2 ⟨b,by omega,B,fun i => (sz i).le,h⟩)) lo

/-- The entire interval between two classical ratios, including
the right endpoint. The transition is decided at each integer order. -/
theorem transition {k v : ℕ} (hk : 13 ≤ k) (lo : 13*k < 4*v) (hi : 3*v ≤ 10*k) :
    IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin v), (∀ i, (B i).card = k) ∧
        ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} (if v ≤ target k then 14 else 15) := by
  split_ifs with good
  · obtain ⟨b,few,h⟩ := restrict (by omega : k ≤ v) good (maximum_7 (by omega)).1
    have eq := le_antisymm few (at_least (by omega) lo h)
    subst b
    exact ⟨h,fun _ p => at_least (by omega) lo p⟩
  exact upperStrip hk (lt_of_not_ge good) hi


/-- The first order, among all orders at least k, with minimum exactly fifteen. -/
theorem first_fifteen {k : ℕ} (hk : 13 ≤ k) :
    13*k < 4*(target k + 1) ∧ 3*(target k + 1) ≤ 10*k ∧
      IsLeast {v : ℕ | k ≤ v ∧ IsLeast {b : ℕ | covers v k b} 15} (target k + 1) := by
  have interval : 13*k < 4*(target k + 1) ∧ 3*(target k + 1) ≤ 10*k := by
    by_cases small : k < 25
    · interval_cases k <;> decide
    unfold target
    split <;> omega
  obtain ⟨lo,hi⟩ := interval
  have hit := transition hk lo hi
  rw [ite_eq_right (by omega : ¬target k + 1 ≤ target k)] at hit
  refine ⟨lo,hi,⟨by omega,hit⟩,?_⟩
  rintro v ⟨kv,minimum⟩
  by_contra! smaller
  obtain ⟨b,few,solution⟩ := restrict kv (show v ≤ target k by omega) (maximum_7 (by omega)).1
  have := minimum.2 solution
  omega

end Mills018.Threshold.End27
