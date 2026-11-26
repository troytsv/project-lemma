import FiveOrbit
import Mathlib.Data.Finset.Sum

namespace CoverForty.FiveOrbit
open Finset
open CoverForty.Incidence

def fixedLine : Fin 7 → Fin 5 := ![0,1,2,3,4,0,1]

def coreSlots (R : Line → Nat) (i : Block) : Finset (Fin 7) :=
  univ.filter fun a => i ∈ decode R (fixedLine a)

def normalized (R : Line → Nat) : Prop :=
  ∃ B : Blocks, (∀ i, (B i).card ≤ 12) ∧ L14.CoversPairs B ∧
    ∃ p : Fin 7 ↪ Point, ∀ a, row B (p a) = decode R (fixedLine a)

def Residual (R : Line → Nat) : Prop :=
  ∃ D : Block → Finset (Fin 33), (∀ i, (D i).card + (coreSlots R i).card ≤ 12) ∧
    L14.CoversPairs D ∧ ∀ (w : Fin 33) (j : Fin 5), ∃ i ∈ decode R j, w ∈ D i

private theorem fixedLine_surj : Function.Surjective fixedLine := by
  unfold Function.Surjective
  decide +kernel

private theorem split_points (p : Fin 7 ↪ Point) :
    ∃ e : Fin 33 ⊕ Fin 7 ≃ Point, ∀ a, e (.inr a) = p a := by
  classical
  let S := (univ : Finset (Fin 7)).map p
  have cardS : S.card = 7 := by simp [S]
  let pointOf (a : Fin 7) : {x : Point // x ∈ S} := ⟨p a, mem_map.mpr ⟨a,mem_univ _,rfl⟩⟩
  have bij : Function.Bijective pointOf := by
    constructor
    · intro a b eq
      exact p.injective (congrArg Subtype.val eq)
    · intro x
      obtain ⟨a,_,e⟩ := mem_map.mp x.property
      exact ⟨a,Subtype.ext e⟩
  let marked := Equiv.ofBijective pointOf bij
  let remaining : Fin 33 ≃ {x : Point // x ∉ S} :=
    (Fintype.equivOfCardEq (β := ↥Sᶜ) (by simp [cardS])).trans
      (Equiv.subtypeEquivRight (fun x => mem_compl))
  let e := (Equiv.sumComm (Fin 33) (Fin 7)).trans
    ((Equiv.sumCongr marked remaining).trans (Equiv.sumCompl (· ∈ S)))
  exact ⟨e,fun _ => rfl⟩

private def lift (e : Fin 33 ⊕ Fin 7 ≃ Point) (R : Line → Nat)
    (D : Block → Finset (Fin 33)) : Blocks :=
  fun i => ((D i).disjSum (coreSlots R i)).map e.toEmbedding

@[simp] private theorem mem_lift_left (e : Fin 33 ⊕ Fin 7 ≃ Point) (R : Line → Nat)
    (D : Block → Finset (Fin 33)) (i : Block) (w : Fin 33) :
    e (.inl w) ∈ lift e R D i ↔ w ∈ D i := by simp [lift]

@[simp] private theorem mem_lift_right (e : Fin 33 ⊕ Fin 7 ≃ Point) (R : Line → Nat)
    (D : Block → Finset (Fin 33)) (i : Block) (a : Fin 7) :
    e (.inr a) ∈ lift e R D i ↔ i ∈ decode R (fixedLine a) := by simp [lift,coreSlots]

theorem normalized_iff_residual (R : Line → Nat) (hR : R ∈ representatives) :
    normalized R ↔ Residual R := by
  constructor
  · rintro ⟨B,cap,cov,p,rows⟩
    obtain ⟨e,marked⟩ := split_points p
    let D (i : Block) := univ.filter fun w : Fin 33 => e (.inl w) ∈ B i
    have left (i : Block) (w : Fin 33) :
        w ∈ D i ↔ e (.inl w) ∈ B i := by simp [D]
    have right (i : Block) (a : Fin 7) :
        i ∈ decode R (fixedLine a) ↔ e (.inr a) ∈ B i := by
      rw [← rows a,marked a]
      simp [row]
    have eq (i : Block) : lift e R D i = B i := by
      ext x
      obtain ⟨v,rfl⟩ := e.surjective x
      cases v with
      | inl w => exact (mem_lift_left e R D i w).trans (left i w)
      | inr a => exact (mem_lift_right e R D i a).trans (right i a)
    refine ⟨D,?_,?_,?_⟩
    · intro i
      have b := cap i
      rw [← eq i] at b
      simpa [lift] using b
    · intro w z ne
      obtain ⟨i,a,b⟩ := cov _ _ (e.injective.ne (Sum.inl_injective.ne ne))
      exact ⟨i,(left i w).mpr a,(left i z).mpr b⟩
    · intro w j
      obtain ⟨a,rfl⟩ := fixedLine_surj j
      obtain ⟨i,wIn,aIn⟩ := cov (e (.inl w)) (e (.inr a))
        (e.injective.ne Sum.inl_ne_inr)
      exact ⟨i,(right i a).mpr aIn,(left i w).mpr wIn⟩
  · rintro ⟨D,cap,cov,mixed⟩
    let e : Fin 33 ⊕ Fin 7 ≃ Point := finSumFinEquiv
    let B := lift e R D
    refine ⟨B,fun i => ?_,?_,⟨fun a => e (.inr a), e.injective.comp Sum.inr_injective⟩,?_⟩
    · simpa [B,lift] using cap i
    · intro x y ne
      obtain ⟨z,rfl⟩ := e.surjective x
      obtain ⟨w,rfl⟩ := e.surjective y
      change ∃ i, e z ∈ lift e R D i ∧ e w ∈ lift e R D i
      cases z with
      | inl u =>
        cases w with
        | inl v =>
          have different : u ≠ v := fun h => ne (by rw [h])
          simpa only [mem_lift_left] using cov u v different
        | inr a =>
          obtain ⟨i,aIn,uIn⟩ := mixed u (fixedLine a)
          exact ⟨i,(mem_lift_left e R D i u).mpr uIn,(mem_lift_right e R D i a).mpr aIn⟩
      | inr a =>
        cases w with
        | inl v =>
          obtain ⟨i,aIn,vIn⟩ := mixed v (fixedLine a)
          exact ⟨i,(mem_lift_right e R D i a).mpr aIn,(mem_lift_left e R D i v).mpr vIn⟩
        | inr b =>
          have valid := representatives_valid R hR
          have common : (decode R (fixedLine a) ∩ decode R (fixedLine b)).Nonempty := by
            apply card_pos.mp
            by_cases same : fixedLine a = fixedLine b
            · rw [same,inter_self,valid.1]
              decide
            · rw [valid.2 _ _ same]
              decide
          obtain ⟨i,hi⟩ := common
          exact ⟨i,(mem_lift_right e R D i a).mpr (mem_inter.mp hi).1,
            (mem_lift_right e R D i b).mpr (mem_inter.mp hi).2⟩
    · intro a
      ext i
      simp [row,B]

#print axioms normalized_iff_residual

end CoverForty.FiveOrbit
