module
public import Mills018.Cover

@[expose] public section
open Finset
namespace Mills018.Threshold

/-- Problem 002's scale-37 construction, restricted to 364 labelled points.
The twenty masks use fifteen block labels. -/
private def mask111 : Fin 20 → ℕ := ![401,1110,1334,2188,3585,4632,6434,6465,6472,6496,8235,8964,13440,14656,17120,17672,19074,20485,21122,26640]
private def mult111 : Fin 20 → ℕ := ![18,38,1,24,24,24,12,1,1,23,38,24,24,1,37,24,1,24,1,24]
private def used111 (a : Fin 20) (j : Fin 15) := (mask111 a).testBit j.val

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem fifteen_blocks_364 :
    ∃ B : Fin 15 → Finset (Fin 364), (∀ i, (B i).card = 111) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i := by
  classical
  let X := Σ a : Fin 20, Fin (mult111 a)
  have mass : (∑ a, mult111 a) = 364 := by decide
  have card : Fintype.card X = 364 := by simpa [X] using mass
  let e : X ≃ Fin 364 := Fintype.equivFinOfCardEq card
  let part (j : Fin 15) := (univ.filter (fun a : Fin 20 => used111 a j)).sigma
    (fun a => (univ : Finset (Fin (mult111 a))))
  let raw (j : Fin 15) := (part j).map e.toEmbedding
  have cap : ∀ j : Fin 15, ∑ a ∈ univ.filter (fun a : Fin 20 => used111 a j), mult111 a ≤ 111 := by decide
  have size (j : Fin 15) : (raw j).card ≤ 111 := by simpa [raw,part,X,card_sigma] using cap j
  have extend (j : Fin 15) := (raw j).exists_superset_card_eq (size j)
    (show 111 ≤ Fintype.card (Fin 364) by decide)
  choose B inc sz using extend
  refine ⟨B,sz,?_⟩
  have hit : ∀ a b : Fin 20, ∃ j : Fin 15, used111 a j = true ∧ used111 b j = true := by decide
  intro x y _
  obtain ⟨j,hx,hy⟩ := hit (e.symm x).1 (e.symm y).1
  refine ⟨j, inc j (mem_map.mpr ⟨e.symm x,?_,e.apply_symm_apply x⟩),
    inc j (mem_map.mpr ⟨e.symm y,?_,e.apply_symm_apply y⟩)⟩
  · simpa [part,X,mem_sigma] using hx
  · simpa [part,X,mem_sigma] using hy

end Mills018.Threshold
