import CyclicGap

namespace Design13.Cyclic
open TripleDeck

/-- A physical family is a choice among *all* six-point subsets, independently
    of any cyclic orbit representatives. -/
def physical (chosen : Nat → Bool) := (subsets 13 6).filter chosen

def invariant (chosen : Nat → Bool) : Prop :=
  ∀ b ∈ subsets 13 6, ∀ s ∈ List.range 13, chosen (translate b s) = chosen b

-- A small, structurally recursive sort is used only to certify that the
-- full physical universe is precisely the development of the representatives.
def radixSort : Nat → List Nat → List Nat
  | 0, xs => xs
  | n+1, xs =>
    let p := fun b : Nat => !(b.testBit n)
    radixSort n (xs.filter p) ++ radixSort n (xs.filter (fun b => !(p b)))

theorem radix_perm (n : Nat) (xs : List Nat) : (radixSort n xs).Perm xs := by
  induction n generalizing xs with
  | zero => exact .refl _
  | succ n ih =>
    exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem all_orbits : (developed (representatives 6)).Perm (subsets 13 6) := by
  have h : radixSort 13 (developed (representatives 6)) = radixSort 13 (subsets 13 6) := by
    decide +kernel
  apply (radix_perm 13 _).symm.trans
  rw [h]
  exact radix_perm 13 _

theorem filter_development (chosen : Nat → Bool) (hc : invariant chosen)
    (ss : List Nat) (hh : ∀ b ∈ ss, b ∈ subsets 13 6) :
    (developed ss).filter chosen = developed (ss.filter chosen) := by
  induction ss with
  | nil => rfl
  | cons b ss ih =>
    have hb := hh b (by simp)
    have hr := ih (fun c hh' => hh c (by simp [hh']))
    have eqv : ∀ a ∈ orbit b, chosen a = chosen b := by
      intro a ha
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
      exact hc b hb s hs
    change ((orbit b ++ developed ss).filter chosen) = _
    rw [List.filter_append, hr]
    cases hx : chosen b with
    | false =>
      have hn : (orbit b).filter chosen = [] :=
        List.filter_eq_nil_iff.mpr (fun a ha => by rw [eqv a ha,hx]; decide)
      simp [hn, hx]
    | true =>
      have hy : (orbit b).filter chosen = orbit b :=
        List.filter_eq_self.mpr (fun a ha => (eqv a ha).trans hx)
      simp [hy, hx, developed]

theorem physical_perm (chosen : Nat → Bool) (hc : invariant chosen) :
    (physical chosen).Perm (developed ((representatives 6).filter chosen)) := by
  have h := all_orbits.symm.filter chosen
  rw [filter_development chosen hc (representatives 6) (fun _ hb => (List.mem_filter.mp hb).1)] at h
  exact h

theorem developed_length (ss : List Nat) : (developed ss).length = 13 * ss.length := by
  induction ss with
  | nil => rfl
  | cons b ss ih =>
    change (orbit b ++ developed ss).length = _
    simp [orbit, ih, Nat.mul_add, Nat.add_comm]

theorem perm_error {xs ys : List Nat} (h : xs.Perm ys) :
    error rows (count xs) = error rows (count ys) := by
  have hc : count xs = count ys := funext (fun _ => h.countP_eq _)
  rw [hc]

theorem physical_gap (chosen : Nat → Bool) (hc : invariant chosen)
    (size : (physical chosen).length = 286) :
    error rows (count (physical chosen)) = 0 ∨ 6 ≤ error rows (count (physical chosen)) := by
  have hp := physical_perm chosen hc
  have hl := hp.length_eq
  rw [size, developed_length] at hl
  rw [perm_error hp]
  exact cyclic_gap _ (fun _ h => (List.mem_filter.mp h).1) (by omega)

#print axioms physical_gap

end Design13.Cyclic
