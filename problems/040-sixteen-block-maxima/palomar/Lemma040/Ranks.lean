module

public import Lemma040.Route
public import Lemma040.ALColumnPhysical

@[expose] public section

namespace Heavy

private theorem loss_cons (v : Nat → Nat) (d x : Nat) (xs : List Nat) :
    loss v d (x :: xs) = d - v x + loss v d xs := by
  simp only [loss, List.map_cons, List.sum_cons]

/-- Remove one occurrence. Only a duplicate-free input guarantees its absence afterwards. -/
private theorem splitLoss (v : Nat → Nat) (d x : Nat) (xs : List Nat) (h : x ∈ xs) :
    ∃ zs : List Nat, xs.length = zs.length + 1 ∧
      loss v d xs = d - v x + loss v d zs ∧
      (∀ z ∈ zs, z ∈ xs) ∧
      (∀ z ∈ xs, z ≠ x → z ∈ zs) ∧
      (xs.Nodup → zs.Nodup ∧ x ∉ zs) := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with eq | hx
    · subst y
      exact ⟨ys, rfl, loss_cons v d x ys,
        fun _ hz => List.mem_cons.mpr (.inr hz),
        fun _ hz hne => (List.mem_cons.mp hz).resolve_left hne,
        fun nd => ⟨(List.nodup_cons.mp nd).2, (List.nodup_cons.mp nd).1⟩⟩
    · obtain ⟨zs, len, total, sub, keep, rest⟩ := ih hx
      refine ⟨y :: zs, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, len]
      · rw [loss_cons, total, loss_cons]
        omega
      · intro z hz
        rcases List.mem_cons.mp hz with he | hz'
        · exact List.mem_cons.mpr (.inl he)
        · exact List.mem_cons.mpr (.inr (sub z hz'))
      · intro z hz hzx
        rcases List.mem_cons.mp hz with he | hz'
        · exact List.mem_cons.mpr (.inl he)
        · exact List.mem_cons.mpr (.inr (keep z hz' hzx))
      · intro nd
        obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
        obtain ⟨nd', hx'⟩ := rest ht
        refine ⟨List.nodup_cons.mpr ⟨fun hz => hn (sub y hz), nd'⟩, ?_⟩
        intro ha
        rcases List.mem_cons.mp ha with he | hz
        · exact hn (he ▸ hx)
        · exact hx' hz

/-- Each actual mask consumes at most one occurrence from the exception list. -/
theorem boundLoss (v : Nat → Nat) (d cut r : Nat) (xs E : List Nat)
    (nodup : xs.Nodup) (slots : xs.length ≤ r)
    (paid : ∀ x ∈ xs, x ∉ E → cut ≤ v x) :
    loss v d xs ≤ r * (d - cut) + loss v cut E := by
  induction xs generalizing r E with
  | nil => simp [loss]
  | cons x xs ih =>
    obtain ⟨hx, nd⟩ := List.nodup_cons.mp nodup
    rw [List.length_cons] at slots
    cases r with
    | zero => omega
    | succ r =>
      rw [loss_cons, Nat.succ_mul]
      have slots' : xs.length ≤ r := by omega
      have hp (z : Nat) (hz : z ∈ xs) (he : z ∉ E) : cut ≤ v z :=
        paid z (List.mem_cons.mpr (.inr hz)) he
      by_cases he : x ∈ E
      · obtain ⟨F, _, total, _, keep, _⟩ := splitLoss v cut x E he
        have tail := ih (r := r) (E := F) nd slots' (by
          intro z hz hn
          apply hp z hz
          intro hzE
          exact hn (keep z hzE (by intro h; exact hx (h ▸ hz))))
        omega
      · have here := paid x (by simp) he
        have tail := ih (r := r) (E := E) nd slots' hp
        omega

/-- If y occurs, remove y itself. Otherwise charge one actual member of J at y's cost. -/
theorem boundGroup (v : Nat → Nat) (d cut r y : Nat) (ys E J : List Nat)
    (nodup : ys.Nodup) (slots : ys.length ≤ r + 1)
    (hit : ∃ x ∈ ys, x ∈ J) (cheap : ∀ x ∈ J, v y ≤ v x)
    (paid : ∀ x ∈ ys, x ≠ y → x ∉ E → cut ≤ v x) :
    loss v d ys ≤ d - v y + (r * (d - cut) + loss v cut E) := by
  have chosen : ∃ x ∈ ys, v y ≤ v x ∧ (y ∈ ys → x = y) := by
    by_cases h : y ∈ ys
    · exact ⟨y, h, Nat.le_refl _, fun _ => rfl⟩
    · obtain ⟨x, hx, hJ⟩ := hit
      exact ⟨x, hx, cheap x hJ, fun hy => False.elim (h hy)⟩
  obtain ⟨x, hx, hcheap, hfirst⟩ := chosen
  obtain ⟨zs, len, total, sub, _, rest⟩ := splitLoss v d x ys hx
  obtain ⟨nd, hmissing⟩ := rest nodup
  have hy : y ∉ zs := by
    intro hz
    have eq := hfirst (sub y hz)
    exact hmissing (eq.symm ▸ hz)
  have tail := boundLoss v d cut r zs E nd (by omega) (by
    intro z hz he
    exact paid z (sub z hz) (by intro h; exact hy (h ▸ hz)) he)
  omega

end Heavy
