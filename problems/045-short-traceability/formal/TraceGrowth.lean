import TraceWords

/- Growth at the two short lengths. Each supply list names actual codewords.
   Restricting C to that list removes repeats before each call to Traces. -/
namespace ShortTrace
set_option autoImplicit false

namespace MarkGrowth

variable {n q t : Nat} {C : Code n q} {x z : Word n q}

private def Team (C : Code n q) (x : Word n q) (t : Nat) (Y : Code n q) : Prop :=
  Y.length ≤ t ∧ ∀ y ∈ Y, y ∈ C ∧ y ≠ x

private theorem beat (i₀ : Fin n) (hc : C.Nodup) (tr : Traces C t) (hx : x ∈ C)
    {Y : Code n q} (hy : Team C x t Y) (hd : Desc Y z) :
    ∃ y ∈ C, y ≠ x ∧ agree x z < agree y z := by
  classical
  let Z := C.filter fun y => decide (y ∈ Y)
  have hn : Z.Nodup := List.filter_sublist.nodup hc
  have subC : Z ⊆ C := by
    intro y h
    exact (List.mem_filter.mp h).1
  have subY : Z ⊆ Y := by
    intro y h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  have desc : Desc Z z := by
    intro i
    obtain ⟨y, h, he⟩ := hd i
    exact ⟨y, List.mem_filter.mpr ⟨(hy.2 y h).1, decide_eq_true h⟩, he⟩
  obtain ⟨w, hw, _⟩ := desc i₀
  have small := Nat.le_trans (hn.length_le_of_subset subY) hy.1
  have out : x ∉ Z := fun h => (hy.2 x (subY h)).2 rfl
  obtain ⟨y, h, he⟩ := tr Z hn (List.ne_nil_of_mem hw) small subC z desc x hx out
  exact ⟨y, subC h, (hy.2 y (subY h)).2, he⟩

private theorem score {P : List (Fin n)} (hp : P.Nodup) (he : ∀ i ∈ P, x i = z i) :
    P.length ≤ agree x z := by
  apply hp.length_le_of_subset (l₂ := hits x z)
  intro i hi
  exact List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true (he i hi)⟩

/- P protects enough hits of x. The extra positions A need no disjointness
   or ordering assumptions. Each step can rebuild the entire supply list. -/
private theorem grow (hc : C.Nodup) (tr : Traces C t) (hx : x ∈ C)
    (s : Fin n → Word n q) (hs : ∀ i, s i ∈ C ∧ s i ≠ x ∧ s i i = z i)
    (P : List (Fin n)) (hp : P.Nodup) (h₀ : P ≠ []) (hsmall : P.length ≤ t)
    (hlarge : n + 1 ≤ t + P.length) (hh : ∀ i ∈ P, x i = z i) :
    ∃ y ∈ C, y ≠ x ∧ agree x z < agree y z := by
  obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil P h₀
  have donors (L : List (Fin n)) : ∀ y ∈ L.map s, y ∈ C ∧ y ≠ x := by
    intro y h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact ⟨(hs i).1, (hs i).2.1⟩
  have supply (L : List (Fin n)) (j : Fin n) (hj : j ∈ L) :
      ∃ y ∈ L.map s, y j = z j :=
    ⟨s j, List.mem_map.mpr ⟨j, hj, rfl⟩, (hs j).2.2⟩
  have reach (A : List (Fin n)) :
      ∃ Y : Code n q, Team C x t Y ∧
        ∀ j, j ∈ P ∨ j ∈ A → ∃ y ∈ Y, y j = z j := by
    induction A with
    | nil =>
      refine ⟨P.map s, ⟨?_, donors P⟩, ?_⟩
      · rw [List.length_map]
        exact hsmall
      · intro j hj
        exact supply P j (hj.resolve_right List.not_mem_nil)
    | cons i A ih =>
      obtain ⟨Y, hy, cover⟩ := ih
      obtain ⟨d, hd, _⟩ := cover i₀ (Or.inl hi₀)
      let w : Word n q := fun j => if j ∈ P ∨ j ∈ A then z j else d j
      have keep (j : Fin n) (hj : j ∈ P ∨ j ∈ A) : w j = z j := ite_eq_left hj
      have desc : Desc Y w := by
        intro j
        by_cases hj : j ∈ P ∨ j ∈ A
        · rw [keep j hj]
          exact cover j hj
        · exact ⟨d, hd, by simp [w, hj]⟩
      have protectedHits : P.length ≤ agree x w :=
        score hp (fun j hj => (hh j hj).trans (keep j (Or.inl hj)).symm)
      obtain ⟨y, hyC, hyx, win⟩ := beat i₀ hc tr hx hy desc
      let miss := (List.finRange n).filter fun j => !(decide (y j = w j))
      have splitCount : agree y w + miss.length = n := by
        have h := (List.filter_append_perm (fun j : Fin n => decide (y j = w j))
          (List.finRange n)).length_eq
        rw [List.length_append, List.length_finRange] at h
        exact h
      -- Keep the winner and restore position i and all of the winner's misses.
      refine ⟨y :: (i :: miss).map s, ⟨?_, ?_⟩, ?_⟩
      · rw [List.length_cons, List.length_map, List.length_cons]
        omega
      · intro v hv
        rcases List.mem_cons.mp hv with he | hv'
        · subst v
          exact ⟨hyC, hyx⟩
        · exact donors (i :: miss) v hv'
      · intro j hj
        have restore (h : j ∈ i :: miss) : ∃ v ∈ y :: (i :: miss).map s, v j = z j := by
          obtain ⟨v, hv, he⟩ := supply (i :: miss) j h
          exact ⟨v, List.mem_cons_of_mem y hv, he⟩
        by_cases hji : j = i
        · exact restore (List.mem_cons.mpr (Or.inl hji))
        have old : j ∈ P ∨ j ∈ A := by
          rcases hj with h | h
          · exact Or.inl h
          · exact Or.inr ((List.mem_cons.mp h).resolve_left hji)
        by_cases he : y j = w j
        · exact ⟨y, List.mem_cons_self, he.trans (keep j old)⟩
        · apply restore
          apply List.mem_cons_of_mem
          exact List.mem_filter.mpr ⟨List.mem_finRange j, by simp [he]⟩
  obtain ⟨Y, hy, cover⟩ := reach (List.finRange n)
  exact beat i₀ hc tr hx hy (fun j => cover j (Or.inr (List.mem_finRange j)))

private theorem avoid {u : Word n q} {i : Fin n} (hu : u ∈ C) (hm : Mark C u i)
    (v : Word n q) : ∃ y ∈ C, y ≠ v ∧ y i = u i := by
  by_cases he : u = v
  · subst v
    exact hm
  · exact ⟨u, hu, he, rfl⟩

/- Use the original marked row to choose z, then reselect the protected
   positions from a maximizer. Its hits need not be the original ones. -/
private theorem obstruction (hc : C.Nodup) (rep : Repeated C) (tr : Traces C t)
    {u : Word n q} (hu : u ∈ C) (L : List (Fin n)) (hl : L.Nodup)
    (hm : ∀ i ∈ L, Mark C u i) (hpos : 0 < L.length) (ht : L.length ≤ t)
    (hn : n + 1 ≤ t + L.length) : False := by
  have choices (i : Fin n) : ∃ b : Fin q, (i ∈ L → u i = b) ∧
      ∀ v : Word n q, ∃ y ∈ C, y ≠ v ∧ y i = b := by
    by_cases hi : i ∈ L
    · exact ⟨u i, fun _ => rfl, avoid hu (hm i hi)⟩
    · obtain ⟨w, hw, hmw⟩ := rep i
      exact ⟨w i, fun h => False.elim (hi h), avoid hw hmw⟩
  obtain ⟨z, hz⟩ := Classical.axiomOfChoice choices
  let f := fun v : Word n q => agree v z
  let x := C.maxOn f (List.ne_nil_of_mem hu)
  have hx : x ∈ C := List.maxOn_mem (f := f) (h := List.ne_nil_of_mem hu)
  have best (v : Word n q) (hv : v ∈ C) : agree v z ≤ agree x z :=
    List.le_apply_maxOn_of_mem (f := f) hv
  have counted : L.length ≤ agree u z := score hl (fun i hi => (hz i).1 hi)
  have enough : L.length ≤ (hits x z).length := Nat.le_trans counted (best u hu)
  let P := (hits x z).take L.length
  have hlen : P.length = L.length := List.length_take_of_le enough
  have distinct : (hits x z).Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
  have hp : P.Nodup := (List.take_sublist _ _).nodup distinct
  have h₀ : P ≠ [] := by
    intro h
    rw [h, List.length_nil] at hlen
    omega
  have hh (i : Fin n) (hi : i ∈ P) : x i = z i := by
    have hi' : i ∈ hits x z := List.mem_of_mem_take hi
    unfold hits at hi'
    exact of_decide_eq_true (List.mem_filter.mp hi').2
  obtain ⟨s, hs⟩ := Classical.axiomOfChoice (fun i => (hz i).2 x)
  have small : P.length ≤ t := by
    rw [hlen]
    exact ht
  have large : n + 1 ≤ t + P.length := by
    rw [hlen]
    exact hn
  obtain ⟨y, hy, _, win⟩ := grow hc tr hx s hs P hp h₀ small large hh
  exact Nat.not_lt_of_ge (best y hy) win

end MarkGrowth

theorem firstMarks :
    ∀ (t q : Nat), 2 ≤ t → 0 < q → ∀ C : Code (t + 1) q,
      C.Nodup → Repeated C → Traces C t → Single C := by
  intro t q ht _ C hc rep tr x hx i j hi hj
  by_cases he : i = j
  · exact he
  · apply False.elim
    refine MarkGrowth.obstruction hc rep tr hx [i, j] (by simp [he]) ?_ (by simp) ht
      (Nat.le_refl _)
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> assumption

theorem secondMarks :
    ∀ (t q : Nat), 3 ≤ t → 0 < q → ∀ C : Code (t + 2) q,
      C.Nodup → Repeated C → Traces C t → TwoMarks C := by
  classical
  intro t q ht _ C hc rep tr x hx
  by_cases ha : ∃ i, Mark C x i
  · obtain ⟨i, hi⟩ := ha
    by_cases hb : ∃ j, Mark C x j ∧ j ≠ i
    · obtain ⟨j, hj, hji⟩ := hb
      refine ⟨i, j, ?_⟩
      intro k hk
      by_cases hki : k = i
      · exact Or.inl hki
      by_cases hkj : k = j
      · exact Or.inr hkj
      apply False.elim
      refine MarkGrowth.obstruction hc rep tr hx [k, j, i] (by simp [hki, hkj, hji])
        ?_ (by simp) ht (Nat.le_refl _)
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> assumption
    · refine ⟨i, i, ?_⟩
      intro j hj
      by_cases hji : j = i
      · exact Or.inl hji
      · exact False.elim (hb ⟨j, hj, hji⟩)
  · refine ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ?_⟩
    intro j hj
    exact False.elim (ha ⟨j, hj⟩)

end ShortTrace
