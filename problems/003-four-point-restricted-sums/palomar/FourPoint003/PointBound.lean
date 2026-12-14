module

public import FourPoint003.Checked
public import FourPoint003.Quartet
public import Mathlib.Tactic

@[expose] public section

namespace FourPointRestrictedSums
open LinearCertificate ReflectionProof

private def coordinates {p : Nat} (a b c d : ZMod p) (i : Fin 4) : ZMod p :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

set_option maxHeartbeats 1000000 in
theorem point_bound : PointBound := by
  intro p _ hp a b c d hcard hdis
  have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    unfold points at hcard
    simp only [Finset.card_insert_eq_ite, Finset.mem_insert, Finset.mem_singleton,
      Finset.card_singleton] at hcard
    split at hcard <;> split at hcard <;> split at hcard <;> simp_all
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hne
  have apart (u v : ZMod p) (hu : u ∈ images a b c d) (hv : v ∈ points a b c d) :
      u ≠ v := fun huv => Finset.disjoint_left.mp hdis hv (huv ▸ hu)
  apply LinearCertificate.sound hp (coordinates a b c d) (images a b c d)
    negatives outputs 5 [] certificate
  · intro row hr
    simp only [negatives, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals intro h
    all_goals norm_num [eval, coordinates] at h
    · apply hab
      linear_combination h
    · apply hac
      linear_combination h
    · apply had
      linear_combination h
    · apply hbc
      linear_combination h
    · apply hbd
      linear_combination h
    · apply hcd
      linear_combination h
    · apply apart (2*a-b) c (by simp [images]) (by simp [points])
      linear_combination h
    · apply apart (2*a-b) d (by simp [images]) (by simp [points])
      linear_combination h
    · apply apart (2*a-c) d (by simp [images]) (by simp [points])
      linear_combination h
    · apply apart (2*b-a) c (by simp [images]) (by simp [points])
      linear_combination h
    · apply apart (2*b-a) d (by simp [images]) (by simp [points])
      linear_combination h
    · apply apart (2*b-c) d (by simp [images]) (by simp [points])
      linear_combination h
    · apply apart (2*c-a) b (by simp [images]) (by simp [points])
      linear_combination h
    · apply apart (2*c-a) d (by simp [images]) (by simp [points])
      linear_combination h
    · apply apart (2*c-b) d (by simp [images]) (by simp [points])
      linear_combination h
    · apply apart (2*d-a) b (by simp [images]) (by simp [points])
      linear_combination h
    · apply apart (2*d-a) c (by simp [images]) (by simp [points])
      linear_combination h
    · apply apart (2*d-b) c (by simp [images]) (by simp [points])
      linear_combination h
  · intro row hr
    simp only [outputs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [eval, coordinates, images, sub_eq_add_neg, add_comm, add_left_comm]
  · simp
  · exact certificate_valid

end FourPointRestrictedSums
