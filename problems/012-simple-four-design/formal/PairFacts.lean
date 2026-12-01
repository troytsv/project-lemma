import CyclicIncidence
import Radix

namespace Design13.Cyclic.PairEncoding
open TripleDeck

def triangle : List Nat → List (Nat × Nat)
  | [] => []
  | a :: rest => (a :: rest).map (fun b => (a,b)) ++ triangle rest

def encoded (q : Nat × Nat) : Nat := sumKey (vector triples q.1) (vector triples q.2)

theorem encoded_eq (q : Nat × Nat) : encoded q =
    (triples.map (fun t => (cell q.1 t + cell q.2 t)%3)).foldr (fun d z => d+3*z) 0 := by
  unfold encoded sumKey vector
  rw [List.zipWith_map, List.zipWith_self]
  apply congrArg (List.foldr _ 0)
  apply List.map_congr_left
  intro t _
  exact (Nat.add_mod _ _ _).symm

theorem triangle_keys (rs : List Nat) :
    (triangle rs).map encoded = pairs (rs.map (vector triples)) := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    simp only [triangle, List.map_cons, List.map_append, List.map_map, pairs, ih]
    rfl

set_option maxRecDepth 12000 in
theorem same_pairs :
    (rows.flatMap fun a => (rows.filter (fun b => a ≤ b)).map (fun b => (a,b))) =
    triangle rows := by decide +kernel

set_option maxRecDepth 100000 in
theorem no_collisions :
    ((triangle rows).map encoded).Nodup := by
  rw [triangle_keys]
  apply distinct_sound 36
  have h := checkPairSums
  simp only [audit, Bool.and_eq_true] at h
  simpa only [rows, triples] using h.2
end Design13.Cyclic.PairEncoding

namespace Design13.Cyclic

def candidates : List (Nat × Nat) :=
  rows.flatMap fun a => (rows.filter (fun b => a ≤ b)).map (fun b => (a,b))

def key (q : Nat × Nat) : Nat :=
  (triples.map (fun t => (cell q.1 t + cell q.2 t)%3)).foldr (fun d z => d+3*z) 0

theorem keys_nodup : (candidates.map key).Nodup := by
  rw [show candidates = PairEncoding.triangle rows from PairEncoding.same_pairs]
  have he : (PairEncoding.triangle rows).map key = (PairEncoding.triangle rows).map PairEncoding.encoded :=
    List.map_congr_left (fun q _ => (PairEncoding.encoded_eq q).symm)
  rw [he]
  exact PairEncoding.no_collisions
end Design13.Cyclic
