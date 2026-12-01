import TripleDeck

namespace Design13.Cyclic
open TripleDeck

theorem nodup_of_mapped {α β : Type} (f : α → β) (xs : List α)
    (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    obtain ⟨ha,hr⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hh => ha (List.mem_map_of_mem hh), ih hr⟩

theorem partition_nodup {α : Type} (p : α → Bool) (xs : List α)
    (hy : (xs.filter p).Nodup) (hn : (xs.filter (fun a => !(p a))).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases h : p a with
    | true =>
      simp [h] at hy hn
      exact List.nodup_cons.mpr ⟨fun ha => hy.1 ha, ih hy.2 hn⟩
    | false =>
      simp [h] at hy hn
      exact List.nodup_cons.mpr ⟨fun ha => hn.1 ha, ih hy hn.2⟩

theorem distinct_sound (n : Nat) (xs : List Nat) (h : distinct n xs = true) : xs.Nodup := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => exact .nil
    | cons a xs =>
      cases xs with
      | nil => simp
      | cons b xs => simp [distinct] at h
  | succ n ih =>
    cases xs with
    | nil => exact .nil
    | cons a xs =>
      cases xs with
      | nil => simp
      | cons b xs =>
        simp only [distinct, List.partition_eq_filter_filter, Bool.and_eq_true] at h
        exact partition_nodup _ _ (nodup_of_mapped _ _ (ih _ h.1)) (nodup_of_mapped _ _ (ih _ h.2))
end Design13.Cyclic
