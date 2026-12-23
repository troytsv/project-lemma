module

public import Lemma029.Kneser

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc


variable {n k : ℕ}

def overlapSize (p q : Piece n k) : ℕ := (p.val ∩ q.val).card

theorem overlapSize_perm (σ : Equiv.Perm (Fin n)) (p q : Piece n k) :
    overlapSize (piecePerm σ p) (piecePerm σ q) = overlapSize p q := by
  simp only [overlapSize,piecePerm,Equiv.coe_fn_mk,← map_inter,card_map]

abbrev Slices (p q : Piece n k) :=
  ↥(p.val ∩ q.val) ⊕ ↥(p.val \ q.val) ⊕ ↥(q.val \ p.val)

def join3 (p q : Piece n k) : Slices p q → Fin n :=
  Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)

theorem join3Inj (p q : Piece n k) : Function.Injective (join3 p q) := by
  rintro (⟨a,h⟩|⟨a,h⟩|⟨a,h⟩) (⟨b,t⟩|⟨b,t⟩|⟨b,t⟩) e <;> change a=b at e <;>
    subst b <;> first | rfl | (simp only [mem_inter,mem_sdiff] at h t; tauto)

theorem diffEq (p q r s : Piece n k) (e : overlapSize p q = overlapSize r s) :
    Fintype.card ↥(p.val \ q.val) = Fintype.card ↥(r.val \ s.val) := by
  simp only [Fintype.card_coe]
  have x := card_sdiff_add_card_inter p.val q.val
  have y := card_sdiff_add_card_inter r.val s.val
  unfold overlapSize at e
  rw [p.property] at x
  rw [r.property] at y
  omega

theorem liftCommon (p q r s : Piece n k) (e : overlapSize p q = overlapSize r s) :
    ∃ σ : Equiv.Perm (Fin n), piecePerm σ p = r ∧ piecePerm σ q = s := by
  let a := Fintype.equivOfCardEq (α:=↥(p.val ∩ q.val)) (β:=↥(r.val ∩ s.val))
    (by simp only [Fintype.card_coe]; exact e)
  let b := Fintype.equivOfCardEq (diffEq p q r s e)
  let c := Fintype.equivOfCardEq (diffEq q p s r (by
    simpa only [overlapSize,inter_comm q.val p.val,inter_comm s.val r.val] using e))
  let t := Equiv.sumCongr a (Equiv.sumCongr b c)
  obtain ⟨σ,m⟩ := Equiv.Perm.exists_extending_pair (join3 p q) (join3 r s ∘ t)
    (join3Inj p q) ((join3Inj r s).comp t.injective)
  have both (i : Fin n) (u : i ∈ p.val) (v : i ∈ q.val) : σ i ∈ r.val ∩ s.val := by
    let z : ↥(p.val ∩ q.val) := ⟨i,mem_inter.mpr ⟨u,v⟩⟩
    rw [show σ i = (a z).val from m (.inl z)]; exact (a z).property
  refine ⟨σ,?_,?_⟩
  · apply Subtype.ext
    apply eq_of_subset_of_card_le _ (by rw [r.property,(piecePerm σ p).property])
    intro j h
    obtain ⟨i,u,rfl⟩ := mem_map.mp h
    change σ i ∈ r.val
    by_cases v : i ∈ q.val
    · exact (mem_inter.mp (both i u v)).1
    let z : ↥(p.val \ q.val) := ⟨i,mem_sdiff.mpr ⟨u,v⟩⟩
    rw [show σ i = (b z).val from m (.inr (.inl z))]
    exact (mem_sdiff.mp (b z).property).1
  · apply Subtype.ext
    apply eq_of_subset_of_card_le _ (by rw [s.property,(piecePerm σ q).property])
    intro j h
    obtain ⟨i,v,rfl⟩ := mem_map.mp h
    change σ i ∈ s.val
    by_cases u : i ∈ p.val
    · exact (mem_inter.mp (both i u v)).2
    let z : ↥(q.val \ p.val) := ⟨i,mem_sdiff.mpr ⟨v,u⟩⟩
    rw [show σ i = (c z).val from m (.inr (.inr z))]
    exact (mem_sdiff.mp (c z).property).1

theorem overlapSizeArcs (j : ℕ) : arcs (fun p q : Piece n k => overlapSize p q = j) := by
  intro p q r s e f
  obtain ⟨σ,a,b⟩ := liftCommon p q r s (e.trans f.symm)
  exact ⟨piecePerm σ,fun x y => by simp only [overlapSize_perm],a,b⟩

end NutInc
