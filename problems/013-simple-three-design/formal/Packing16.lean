import Bisection16
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Basic

namespace Design16.Bisection
open Finset
abbrev Perm := Equiv.Perm (Fin 16)
def act (p : Perm) (B : Points) := B.map p.toEmbedding

theorem act_trans (p q : Perm) (B : Points) :
    act q (act p B) = act (p.trans q) B := by simp [act,Finset.map_map]

private theorem moves_to (A B : Points) (eq : A.card = B.card) :
    ∃ p : Perm, act p A = B := by
  classical
  let f (A : Points) (x : Fin 16) := decide (x ∈ A)
  have sizes (v : Bool) : Fintype.card {x // f A x = v} = Fintype.card {x // f B x = v} := by
    cases v
    · simpa [f,Fintype.card_subtype_compl] using congrArg (fun n : Nat => 16-n) eq
    · simpa [f] using eq
  let E (v : Bool) := Fintype.equivOfCardEq (sizes v)
  let p := Equiv.ofFiberEquiv E
  have sym (x : Fin 16) : f B (p x) = f A x := Equiv.ofFiberEquiv_map E x
  refine ⟨p,?_⟩
  ext x
  obtain ⟨y,rfl⟩ := p.surjective x
  have hf := congrArg (fun b : Bool => b = true) (sym y).symm
  simpa [act,f] using eq_iff_iff.mp hf

def transport (A B : Points) := (univ.filter (fun p : Perm => act p A = B)).card

private theorem transport_same (A B C : Points) (eq : B.card=C.card) :
    transport A B = transport A C := by
  classical
  obtain ⟨q,hq⟩ := moves_to B C eq
  let e : Perm ≃ Perm := ⟨(fun p => p.trans q),(fun p => p.trans q.symm),
    (fun p => by ext x; simp),(fun p => by ext x; simp)⟩
  apply Finset.card_equiv e
  intro p
  simp only [mem_filter,mem_univ,true_and]
  change act p A = B ↔ act (p.trans q) A = C
  rw [← act_trans,← hq]
  exact (Finset.map_injective q.toEmbedding).eq_iff.symm

private theorem seven_transport (A B : Points) (ha : A.card = 7) (hb : B.card = 7) :
    11440 * transport A B = (univ : Finset Perm).card := by
  classical
  let L := (univ : Points).powersetCard 7
  have h : (univ : Finset Perm).card = ∑ C ∈ L, transport A C := by
    apply card_eq_sum_card_fiberwise
    intro p _
    exact mem_powersetCard.mpr ⟨subset_univ _, by simpa [act] using ha⟩
  rw [sum_const_nat (m:=transport A B) (fun C hC =>
    transport_same A C B ((mem_powersetCard.mp hC).2.trans hb.symm))] at h
  have count : L.card = 11440 := by
    rw [show L=(univ : Points).powersetCard 7 from rfl,card_powersetCard]
    decide
  change (univ : Finset Perm).card = L.card * transport A B at h
  rw [count] at h
  exact h.symm

/-- A hypothetical design always has a disjoint relabelled copy. -/
theorem admits_disjoint_relabel (D : Family) (hd : Design D) :
    ∃ p : Perm, ∀ A ∈ D, act p A ∉ D := by
  classical
  have d80 : D.card = 80 := by
    simpa [through,multiplicity] using lower D hd ∅ (by simp)
  let bad (A : Points) := (univ : Finset Perm).filter (fun p => act p A ∈ D)
  have total (A : Points) (ha : A ∈ D) :
      11440 * (bad A).card = 80 * (univ : Finset Perm).card := by
    have fib := sum_card_fiberwise_eq_card_filter (univ : Finset Perm) D (fun p => act p A)
    change ∑ C ∈ D, transport A C = (bad A).card at fib
    rw [← fib,Finset.mul_sum,sum_const_nat (fun C hC => seven_transport A C (hd.1 A ha) (hd.1 C hC)),d80]
  by_contra! failure
  have allBad : D.biUnion bad = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨A,ha,hp⟩ := failure p
    exact mem_biUnion.mpr ⟨A,ha,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  have cover := card_biUnion_le (s:=D) (t:=bad)
  rw [allBad] at cover
  have bound := Nat.mul_le_mul_left 11440 cover
  rw [Finset.mul_sum,sum_const_nat total,d80] at bound
  have positive : 0 < (univ : Finset Perm).card := card_pos.mpr ⟨Equiv.refl _,mem_univ _⟩
  omega

theorem design_image (D : Family) (hd : Design D) (p : Perm) :
    Design (D.image (act p)) := by
  classical
  constructor
  · intro B hB
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hB
    simpa [act] using hd.1 A ha
  · intro T ht
    have inv : act p (act p.symm T) = T := by simp [act,Finset.map_map]
    have e : ((D.image (act p)).filter (T ⊆ ·)) =
        (D.filter ((act p.symm T) ⊆ ·)).image (act p) := by
      ext B
      simp only [mem_filter,mem_image]
      constructor
      · rintro ⟨⟨A,ha,rfl⟩,hT⟩
        refine ⟨A,⟨ha,?_⟩,rfl⟩
        rw [← inv] at hT
        exact Finset.map_subset_map.mp hT
      · rintro ⟨A,⟨ha,hT⟩,rfl⟩
        refine ⟨⟨A,ha,rfl⟩,?_⟩
        rw [← inv]
        exact Finset.map_subset_map.mpr hT
    have hp : Function.Injective (act p) := Finset.map_injective p.toEmbedding
    rw [through,e,Finset.card_image_of_injective _ hp]
    exact hd.2 _ (by simpa [act] using ht)

/-- Every physical design embeds as one part of a simple index-ten design. -/
theorem admits_index_ten_host (D : Family) (hd : Design D) :
    ∃ H : Family, D ⊆ H ∧ (∀ B ∈ H, B.card = 7) ∧
      (∀ T : Points, T.card = 3 → through H T = 10) := by
  classical
  obtain ⟨p,hp⟩ := admits_disjoint_relabel D hd
  let E := D.image (act p)
  have he := design_image D hd p
  have dis : Disjoint D E := by
    rw [Finset.disjoint_left]
    intro B hB hE
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hE
    exact hp A hA hB
  refine ⟨D ∪ E,subset_union_left,?_,?_⟩
  · intro B hB
    rcases mem_union.mp hB with h|h
    · exact hd.1 B h
    · exact he.1 B h
  · intro T hT
    rw [through,filter_union,card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))]
    exact congrArg₂ Nat.add (hd.2 T hT) (he.2 T hT)

#print axioms admits_index_ten_host
end Design16.Bisection
