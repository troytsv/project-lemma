module

public import Lemma038.StableFibreBounds
public import Lemma038.StableFibreAxes

@[expose] public section

/-! Reassemble maximal equality sets across rows with disjoint outputs.
The full property is a greatest subset by inclusion, not just a size bound. -/

namespace AbelianFour.Stability.FibreStep
open AbelianTriple Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {S T P Q R U V : Finset G}

structure Retains (S T R : Finset G) : Prop where
  sub : R ⊆ S
  same : (sums R T).card = 2*R.card
  greatest : ∀ W ⊆ S, (sums W T).card = 2*W.card → W ⊆ R
  cost : S.card - R.card ≤ 4*((sums S T).card - 2*S.card)

lemma keep_all (ok : (sums P T).card = 2*P.card) : Retains P T P :=
  ⟨Subset.refl P,ok,fun _ h _ => h,by omega⟩

lemma exact_parts (ap : Free P) (aq : Free Q) (ft : Free T) (ht : 3 ≤ T.card)
    (ds : Disjoint P Q) (sep : Disjoint (sums P T) (sums Q T))
    (hu : U ⊆ P ∪ Q) (e : (sums U T).card = 2*U.card) :
    (sums (U ∩ P) T).card = 2*(U ∩ P).card ∧
    (sums (U ∩ Q) T).card = 2*(U ∩ Q).card := by
  have s : (U ∩ P) ∪ (U ∩ Q) = U := by
    ext x
    simp only [mem_union,mem_inter]
    have h : x ∈ U → x ∈ P ∨ x ∈ Q := fun m => mem_union.mp (hu m)
    tauto
  have sp : U ∩ P ⊆ P := fun _ h => (mem_inter.mp h).2
  have sq : U ∩ Q ⊆ Q := fun _ h => (mem_inter.mp h).2
  have c := card_union_of_disjoint (ds.mono sp sq)
  have b := separated_count sep sp sq
  rw [s] at c b
  have lp := lower_three (ap.subset sp) ft ht
  have lq := lower_three (aq.subset sq) ft ht
  omega

lemma Retains.join (ap : Free P) (aq : Free Q) (ft : Free T) (ht : 3 ≤ T.card)
    (ds : Disjoint P Q) (sep : Disjoint (sums P T) (sums Q T))
    (p : Retains P T U) (q : Retains Q T V) : Retains (P ∪ Q) T (U ∪ V) := by
  have c := card_union_of_disjoint (ds.mono p.sub q.sub)
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    exact mem_union.mpr ((mem_union.mp hx).imp (fun h => p.sub h) (fun h => q.sub h))
  · rw [separated_count sep p.sub q.sub,c,p.same,q.same,Nat.mul_add]
  · intro W hw e x hx
    obtain ⟨l,r⟩ := exact_parts ap aq ft ht ds sep hw e
    rcases mem_union.mp (hw hx) with hp|hq
    · exact mem_union_left _ (p.greatest _ (fun _ h => (mem_inter.mp h).2) l
        (mem_inter.mpr ⟨hx,hp⟩))
    · exact mem_union_right _ (q.greatest _ (fun _ h => (mem_inter.mp h).2) r
        (mem_inter.mpr ⟨hx,hq⟩))
  · rw [card_union_of_disjoint ds, c, separated_count sep (Subset.refl P) (Subset.refl Q)]
    have lp := lower_three ap ft ht
    have lq := lower_three aq ft ht
    have cp := p.cost
    have cq := q.cost
    omega

lemma discard_small (ap : Free P) (t : G) {a b : G} (pl : Plane a b)
    (cap : P.card ≤ 4) (bad : (sums P (square t a b)).card ≠ 2*P.card) :
    Retains P (square t a b) ∅ := by
  refine ⟨empty_subset _,by simp [sums],?_,?_⟩
  · intro W hw e x hx
    have low := plane_min (ap.subset hw) t pl e ⟨x,hx⟩
    have same := eq_of_subset_of_card_le hw (cap.trans low)
    exact (bad (same ▸ e)).elim
  · have h := square_lower ap t pl
    omega

end AbelianFour.Stability.FibreStep
