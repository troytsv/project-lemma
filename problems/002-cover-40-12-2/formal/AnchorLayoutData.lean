import DoubledAnchor

namespace CoverForty.DoubledAnchor
open Finset
abbrev Mask := Fin 16

def decode (m : Mask) : Signature := univ.filter fun i => m.val.testBit i.val

def encode (s : Signature) : Mask :=
  ⟨(if 0 ∈ s then 1 else 0) + (if 1 ∈ s then 2 else 0) +
   (if 2 ∈ s then 4 else 0) + (if 3 ∈ s then 8 else 0), by
    split <;> split <;> split <;> split <;> decide⟩

theorem roundtrip : ∀ s : Signature, decode (encode s) = s := by decide +kernel

def counts (s : Profile) (m : Mask) : ℕ :=
  (univ.filter fun w => encode (s w) = m).card

def margins (f : Mask → ℕ) : Prop :=
  f 0 = 0 ∧
  f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 = 38 ∧
  f 1 + f 3 + f 5 + f 7 + f 9 + f 11 + f 13 + f 15 = 10 ∧
  f 2 + f 3 + f 6 + f 7 + f 10 + f 11 + f 14 + f 15 = 10 ∧
  f 4 + f 5 + f 6 + f 7 + f 12 + f 13 + f 14 + f 15 = 10 ∧
  f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 = 10

theorem profile_margins {s : Profile} (b : balanced s) : margins (counts s) := by
  have z : counts s 0 = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have h := roundtrip (s p)
    rw [(mem_filter.mp hp).2] at h
    have dz : decode 0 = ∅ := by decide
    rw [dz] at h
    exact (b.1 p).ne_empty h.symm
  have total := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin 38)) (univ : Finset Mask)
    (fun w => encode (s w))
  change (∑ m, counts s m) = _ at total
  simp at total
  have col (i : Fin 4) : (∑ m : Mask, if i ∈ decode m then counts s m else 0) = 10 := by
    let F := (univ : Finset Mask).filter fun m => i ∈ decode m
    have h := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin 38)) F (fun w => encode (s w))
    change (∑ m ∈ F, counts s m) = _ at h
    simpa [F,sum_filter,roundtrip,b.2] using h
  have h0 := col 0
  have h1 := col 1
  have h2 := col 2
  have h3 := col 3
  simp only [Fin.sum_univ_succ] at total h0 h1 h2 h3
  norm_num [Fin.sum_univ_zero] at total
  norm_num [decode,Finset.mem_filter,Fin.sum_univ_zero] at h0 h1 h2 h3
  simp (config := {decide := true}) only [ite_true,ite_false] at h0 h1 h2 h3
  unfold margins
  refine ⟨z,?_,?_,?_,?_,?_⟩ <;> omega

/-- The four anchor profiles. The exceptional masks come first, followed by
the points exclusive to each of the four anchor blocks, in label order. -/
def layoutMasks : Fin 4 → Fin 38 → Mask :=
  ![(fun (i : Fin 38) => (#[7,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,4,4,4,4,4,4,4,4,4,8,8,8,8,8,8,8,8,8,8]).getD i.val 0),
    (fun (i : Fin 38) => (#[3,3,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,4,4,4,4,4,4,4,4,4,4,8,8,8,8,8,8,8,8,8,8]).getD i.val 0),
    (fun (i : Fin 38) => (#[3,5,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,4,4,4,4,4,4,4,4,4,8,8,8,8,8,8,8,8,8,8]).getD i.val 0),
    (fun (i : Fin 38) => (#[3,12,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,4,4,4,4,4,4,4,4,4,8,8,8,8,8,8,8,8,8]).getD i.val 0)]
def layout (c : Fin 4) (x : Fin 38) := decode (layoutMasks c x)

def firstMask : Fin 25 → Mask := (fun (i : Fin 25) => (#[7,11,13,14,3,3,3,3,3,3,5,5,5,5,5,6,6,6,6,9,9,9,10,10,12]).getD i.val 0)
def secondMask : Fin 25 → Mask := (fun (i : Fin 25) => (#[0,0,0,0,3,5,6,9,10,12,5,6,9,10,12,6,9,10,12,9,10,12,10,12,12]).getD i.val 0)
def kind : Fin 25 → Fin 4 := (fun (i : Fin 25) => (#[0,0,0,0,1,2,2,2,2,3,1,2,2,3,2,1,3,2,2,1,2,2,1,2,1]).getD i.val 0)
def rename : Fin 25 → Fin 4 → Fin 4 :=
  ![(fun (i : Fin 4) => (#[0,1,2,3]).getD i.val 0),
    (fun (i : Fin 4) => (#[0,1,3,2]).getD i.val 0),
    (fun (i : Fin 4) => (#[0,2,3,1]).getD i.val 0),
    (fun (i : Fin 4) => (#[1,2,3,0]).getD i.val 0),
    (fun (i : Fin 4) => (#[0,1,2,3]).getD i.val 0),
    (fun (i : Fin 4) => (#[0,1,2,3]).getD i.val 0),
    (fun (i : Fin 4) => (#[1,0,2,3]).getD i.val 0),
    (fun (i : Fin 4) => (#[0,1,3,2]).getD i.val 0),
    (fun (i : Fin 4) => (#[1,0,3,2]).getD i.val 0),
    (fun (i : Fin 4) => (#[0,1,2,3]).getD i.val 0),
    (fun (i : Fin 4) => (#[0,2,1,3]).getD i.val 0),
    (fun (i : Fin 4) => (#[2,0,1,3]).getD i.val 0),
    (fun (i : Fin 4) => (#[0,2,3,1]).getD i.val 0),
    (fun (i : Fin 4) => (#[0,2,1,3]).getD i.val 0),
    (fun (i : Fin 4) => (#[2,0,3,1]).getD i.val 0),
    (fun (i : Fin 4) => (#[1,2,0,3]).getD i.val 0),
    (fun (i : Fin 4) => (#[1,2,0,3]).getD i.val 0),
    (fun (i : Fin 4) => (#[1,2,3,0]).getD i.val 0),
    (fun (i : Fin 4) => (#[2,1,3,0]).getD i.val 0),
    (fun (i : Fin 4) => (#[0,3,1,2]).getD i.val 0),
    (fun (i : Fin 4) => (#[3,0,1,2]).getD i.val 0),
    (fun (i : Fin 4) => (#[3,0,2,1]).getD i.val 0),
    (fun (i : Fin 4) => (#[1,3,0,2]).getD i.val 0),
    (fun (i : Fin 4) => (#[3,1,2,0]).getD i.val 0),
    (fun (i : Fin 4) => (#[2,3,0,1]).getD i.val 0)]
def labelled (j : Fin 25) (w : Fin 38) : Signature :=
  (layout (kind j) w).image (rename j)

def rare (m : Mask) : Bool := decide (2 ≤ (decode m).card)
def marks (j : Fin 25) (m : Mask) : ℕ :=
  (if firstMask j = m then 1 else 0) + (if secondMask j = m then 1 else 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem certified_rows : ∀ j : Fin 25,
    Function.Injective (rename j) ∧ balanced (labelled j) ∧
    ∀ m, rare m = true → counts (labelled j) m = marks j m := by
  unfold balanced Function.Injective
  decide +kernel

end CoverForty.DoubledAnchor
