/- A finite inventory of distinct nodes. The sum type separates base nodes,
   diagonal witnesses and ports. A port records both its panel and orientation. -/
module

public import Proof.Gems
public import Proof.Path
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace Thin.Gem
open ThinWrap Finset

private abbrev Ports (r : ℕ) := ((Fin 2 × Fin 2) × Fin r) × Fin (r+1)
private abbrev Bases (r : ℕ) := Fin (r+1) × Fin (r+1)
private def spanWidth (r : ℕ) := if r%2=0 then r else r+1
private abbrev Diags (r : ℕ) := Fin r × Fin (spanWidth r)
private abbrev Stock (r : ℕ) := (Ports r ⊕ Bases r) ⊕ Diags r

variable {r : ℕ}

private def portNode (p : Ports r) : Node :=
  .port p.1.1.1.val
    (if p.1.1.2.val=0 then (2*(p.2.val : Int),2*(p.1.2.val : Int)+1)
     else (2*(p.1.2.val : Int)+1,2*(p.2.val : Int)))

private theorem port_ok (p : Ports r) : allowed r (portNode p) := by
  obtain ⟨⟨⟨a,b⟩,j⟩,i⟩ := p
  have ha := a.isLt
  have hi := i.isLt
  have hj := j.isLt
  dsimp only [portNode]
  split <;> simp only [allowed,panels,site] <;> omega

private theorem port_one (p q : Ports r) (e : portNode p=portNode q) : p=q := by
  obtain ⟨⟨⟨a,b⟩,j⟩,i⟩ := p
  obtain ⟨⟨⟨c,d⟩,l⟩,k⟩ := q
  have hb := b.isLt
  have hd := d.isLt
  simp only [Prod.mk.injEq,Fin.ext_iff]
  dsimp only [portNode] at e
  split_ifs at e <;> simp only [Node.port.injEq,Prod.mk.injEq] at e <;> omega

private def baseNode (p : Bases r) : Node := .base (p.1.val,p.2.val)

private theorem base_ok (p : Bases r) : allowed r (baseNode p) := by
  have hi := p.1.isLt
  have hj := p.2.isLt
  simp only [baseNode,allowed,matrix]
  omega

private theorem base_one (p q : Bases r) (e : baseNode p=baseNode q) : p=q := by
  simp only [baseNode,Node.base.injEq,Prod.mk.injEq] at e
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/- In odd order the sum of the coordinates tells whether to undo the swap. -/
private def diagNode (p : Diags r) : Node :=
  .via (if r%2=0 ∨ (p.1.val+p.2.val)%2=0 then ((p.1.val : Int),(p.2.val : Int))
        else ((p.2.val : Int),(p.1.val : Int)))

private theorem diag_ok (p : Diags r) : allowed r (diagNode p) := by
  have hi := p.1.isLt
  have hj : p.2.val < (if r%2=0 then r else r+1) := p.2.isLt
  unfold diagNode
  split <;> simp only [allowed,matrix,source] <;> split_ifs at hj ⊢ <;> omega

private theorem diag_one (p q : Diags r) (e : diagNode p=diagNode q) : p=q := by
  unfold diagNode at e
  split_ifs at e <;> simp only [Node.via.injEq,Prod.mk.injEq] at e <;>
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private def emit (r : ℕ) : Stock r → Node
  | .inl (.inl p) => portNode p
  | .inl (.inr p) => baseNode p
  | .inr p => diagNode p

private theorem emit_ok (p : Stock r) : allowed r (emit r p) := by
  rcases p with (p|p)|p
  · exact port_ok p
  · exact base_ok p
  exact diag_ok p

private theorem emit_one (r : ℕ) : Function.Injective (emit r) := by
  rintro ((p|p)|p) ((q|q)|q) e
  · rw [port_one p q e]
  · cases e
  · cases e
  · cases e
  · rw [base_one p q e]
  · cases e
  · cases e
  · cases e
  rw [diag_one p q e]

theorem inventory (r : ℕ) (U : Finset Node) (h : ∀ p, allowed (r : Int) p → p ∈ U) :
    4*r*(r+1)+(r+1)*(r+1)+(if r%2=0 then r*r else r*(r+1)) ≤ U.card := by
  have cover : univ.image (emit r) ⊆ U := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact h _ (emit_ok i)
  have bound := card_le_card cover
  rw [card_image_of_injective _ (emit_one r),card_univ] at bound
  rw [Fintype.card_sum,Fintype.card_sum] at bound
  repeat rw [Fintype.card_prod] at bound
  repeat rw [Fintype.card_fin] at bound
  unfold spanWidth at bound
  split_ifs at bound ⊢ <;> exact bound

end Thin.Gem
