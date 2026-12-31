import TraceWords

/- A parent wins on the original positions. Deleting and reindexing
   columns is unnecessary. K lists positions common to all words. -/
namespace ShortTrace
set_option autoImplicit false

variable {n q t : Nat} {C Y : Code n q} {z : Word n q}

theorem scored_iff {u : Word n q} {i : Fin n} : i ∈ hits u z ↔ u i = z i := by
  change i ∈ (List.finRange n).filter (fun k => decide (u k = z k)) ↔ u i = z i
  simp

theorem parent_pair_off (K : List (Fin n)) (wide : Y.length + K.length < n)
    (desc : Desc Y z) :
    ∃ y ∈ Y, ∃ i j, i ≠ j ∧ i ∉ K ∧ j ∉ K ∧ y i = z i ∧ y j = z j := by
  apply Classical.byContradiction
  intro no
  have slot (y : Word n q) : ∃ i, y ∈ Y → ∀ j, j ∉ K → y j = z j → j = i := by
    by_cases h : ∃ i, i ∉ K ∧ y i = z i
    · obtain ⟨i,hi,ei⟩ := h
      exact ⟨i,fun hy j hj ej => Classical.byContradiction
        (fun ne => no ⟨y,hy,j,i,ne,hj,hi,ej,ei⟩)⟩
    · exact ⟨⟨0,by omega⟩,fun _ j hj ej => False.elim (h ⟨j,hj,ej⟩)⟩
  let p := fun y => Classical.choose (slot y)
  have cover : List.finRange n ⊆ Y.map p ++ K := by
    intro i _
    by_cases hi : i ∈ K
    · exact List.mem_append_right _ hi
    obtain ⟨y,hy,ey⟩ := desc i
    have e : i = p y := Classical.choose_spec (slot y) hy i hi ey
    exact List.mem_append_left _ (List.mem_map.mpr ⟨y,hy,e.symm⟩)
  have h := (List.nodup_finRange n).length_le_of_subset cover
  rw [List.length_finRange, List.length_append, List.length_map] at h
  exact Nat.not_lt_of_ge h wide

/-- All parents and the outsider hit the common positions. The outsider
    can hit at most once elsewhere, but one parent hits at least twice. -/
theorem traces_off (K : List (Fin n)) (nd : K.Nodup) (wide : t + K.length < n)
    (common : ∀ i ∈ K, ConstantAt C i)
    (few : ∀ x ∈ C, ∀ i j, i ∉ K → j ∉ K → Mark C x i → Mark C x j → i = j) :
    Traces C t := by
  intro Y _ _ small sub z desc x hx out
  obtain ⟨y,hy,i,j,ne,hi,hj,ei,ej⟩ :=
    parent_pair_off K (by omega : Y.length + K.length < n) desc
  have triple : (i :: j :: K).Nodup :=
    List.nodup_cons.mpr ⟨by simp [ne,hi],List.nodup_cons.mpr ⟨hj,nd⟩⟩
  have lower : i :: j :: K ⊆ hits y z := by
    intro r hr
    apply scored_iff.mpr
    rcases List.mem_cons.mp hr with e | hr
    · subst r
      exact ei
    rcases List.mem_cons.mp hr with e | hr
    · subst r
      exact ej
    obtain ⟨v,hv,ev⟩ := desc r
    exact (common r hr y (sub hy) v (sub hv)).trans ev
  have high : K.length + 2 ≤ agree y z := triple.length_le_of_subset lower
  have share (r : Fin n) (h : r ∈ hits x z) : Mark C x r := by
    obtain ⟨v,hv,ev⟩ := desc r
    have e := scored_iff.mp h
    exact ⟨v,sub hv,fun eq => out (eq ▸ hv),ev.trans e.symm⟩
  have slot : ∃ p, hits x z ⊆ p :: K := by
    by_cases h : ∃ r, r ∈ hits x z ∧ r ∉ K
    · obtain ⟨p,hp,np⟩ := h
      refine ⟨p,?_⟩
      intro r hr
      by_cases nr : r ∈ K
      · exact List.mem_cons_of_mem _ nr
      exact List.mem_cons.mpr (.inl (few x hx r p nr np (share r hr) (share p hp)))
    · refine ⟨i,?_⟩
      intro r hr
      exact List.mem_cons_of_mem _ (Classical.byContradiction (fun nr => h ⟨r,hr,nr⟩))
  obtain ⟨p,hp⟩ := slot
  have distinct : (hits x z).Nodup := List.Nodup.sublist List.filter_sublist
    (List.nodup_finRange n)
  have low : agree x z ≤ K.length + 1 := distinct.length_le_of_subset hp
  exact ⟨y,hy,by omega⟩

theorem single_sufficient (wide : t < n) (s : Single C) : Traces C t :=
  traces_off [] List.nodup_nil wide (fun _ h => False.elim (List.not_mem_nil h))
    (fun x hx i j _ _ => s x hx i j)

theorem constant_sufficient {a : Fin n} (wide : t + 1 < n)
    (ca : ConstantAt C a) (s : SingleOff C a) : Traces C t := by
  refine traces_off [a] (by simp) wide ?_ ?_
  · intro i hi
    have e : i = a := List.mem_singleton.mp hi
    subst i
    exact ca
  · intro x hx i j hi hj
    exact s x hx i j (fun e => hi (List.mem_singleton.mpr e))
      (fun e => hj (List.mem_singleton.mpr e))

/-- These two interfaces are for the numerical constructions, which may
    have injective columns. Neither input requires repetition. -/
theorem firstSuff : ∀ (t q : Nat), 2 ≤ t → 0 < q → ∀ B : Code (t + 1) q,
    B.Nodup → Single B → Traces B t := by
  intro t q _ _ B _ s
  exact single_sufficient (Nat.lt_succ_self t) s

theorem secondSuff : ∀ (t q : Nat), 3 ≤ t → 0 < q → ∀ B : Code (t + 2) q,
    B.Nodup → (Single B ∨ ∃ a, ConstantAt B a ∧ SingleOff B a) → Traces B t := by
  intro t q _ _ B _ s
  rcases s with h | ⟨a,ca,h⟩
  · exact single_sufficient (by omega) h
  · exact constant_sufficient (Nat.lt_succ_self (t + 1)) ca h

end ShortTrace
