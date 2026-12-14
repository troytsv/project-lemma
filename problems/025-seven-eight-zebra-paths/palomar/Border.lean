module

public import Odd
public import Every

@[expose] public section

namespace Border
open Zebra Finset Splice

def label {r n : ℕ} (p : Cell r n) : ℕ :=
  if n=3 then 2*(p.1.val%3%2) + ((p.1.val+p.2.val/2)%2) else (p.1.val+(if p.2.val=1 ∨ p.2.val=2 then 1 else 0))%2

def core (r n j : ℕ) := (univ : Finset (Cell r n)).filter fun p =>
  label p=j ∧ 2 ≤ (univ.filter (Move p)).card

def test (r n t : ℕ) : Prop :=
  (∀ x y : Cell r n, Move x y → label x=label y) ∧
  (core r n 0).card ≤ t ∧ (core r n 1).card ≤ t ∧ (core r n 2).card ≤ t ∧ (core r n 3).card ≤ t
instance (r n t : ℕ) : Decidable (test r n t) := by unfold test; infer_instance

theorem upper {m r n t : ℕ} (h : Physical.existsPath r n m) (cert : test r n t) :
    m ≤ t+2 := by
  obtain ⟨f,p⟩ := (Physical.sameDomain _ _ _).mp h
  obtain ⟨same,zero,one,two,three⟩ := cert
  by_cases sz : m≤2
  · omega
  let z : Fin m := ⟨0,by omega⟩
  have lab (i : ℕ) (hi : i<m) : label (f ⟨i,hi⟩) = label (f z) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have w : i<m := by omega
      exact (same _ _ (p.2 ⟨i,w⟩ ⟨i+1,hi⟩ rfl)).symm.trans (ih w)
  let g : Fin (m-2) → Fin m := fun i => ⟨i.val+1,by omega⟩
  have inj : Function.Injective g := by
    intro i j h
    have he := congrArg Fin.val h
    apply Fin.ext
    simp only [g] at he
    omega
  have sub : (univ.image (f ∘ g)) ⊆ core r n (label (f z)) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨mem_univ _,lab _ _,?_⟩
    let a : Fin m := ⟨i.val,by omega⟩
    let b : Fin m := ⟨i.val+2,by omega⟩
    have ne : f a ≠ f b := by
      intro e
      have bad := congrArg Fin.val (p.1 e)
      simp only [a,b] at bad
      omega
    have lo : {f a,f b} ⊆ univ.filter (Move (f (g i))) := by
      intro y hy
      rcases mem_insert.mp hy with e|e
      · exact mem_filter.mpr ⟨mem_univ _,e.symm ▸ move_symm (p.2 a (g i) rfl)⟩
      · rw [mem_singleton] at e
        exact mem_filter.mpr ⟨mem_univ _,e.symm ▸ p.2 (g i) b rfl⟩
    simpa [ne] using card_le_card lo
  have cnt := card_le_card sub
  rw [card_image_of_injective _ (p.1.comp inj),card_univ,Fintype.card_fin] at cnt
  have bound : label (f z) < 4 := by unfold label; split_ifs <;> omega
  interval_cases e : label (f z) <;> omega

theorem slim {r n m : ℕ} (hn : n≤2) (h : Physical.existsPath r n m) :
    m ≤ if n=0 then 0 else 1 := by
  obtain ⟨f,p⟩ := (Physical.sameDomain _ _ _).mp h
  split
  · next he =>
      by_contra! hu
      have x := (f ⟨0,by omega⟩).2.isLt
      omega
  · by_contra! hu
    let a : Fin m := ⟨0,by omega⟩
    let b : Fin m := ⟨1,by omega⟩
    have e := p.2 a b rfl
    let d := fun (u v : ℕ) => max u v - min u v
    change (d (f a).1.val (f b).1.val = 2 ∧ d (f a).2.val (f b).2.val = 3) ∨
      (d (f a).1.val (f b).1.val = 3 ∧ d (f a).2.val (f b).2.val = 2) at e
    unfold d at e
    omega

set_option maxRecDepth 6000
theorem fullSeven (n m : ℕ) : Physical.existsPath 7 n m ↔ m ≤ seven n := by
  refine ⟨fun h => ?_,fun h => (all7 _ _ h).1⟩
  by_cases wide : 8≤n
  · rw [seven,ite_eq_left wide]
    exact (exact7 n m wide).mp h
  interval_cases n
  · exact slim (by decide) h
  · exact slim (by decide) h
  · exact slim (by decide) h
  · exact upper (t:=1) h (by decide +kernel)
  · exact upper (t:=10) h (by decide +kernel)
  · exact (Corners.fiveSeven m).mp h
  · exact (seven_exact 6 m (by decide)).mp h
  · exact (Corners.square m).mp h

theorem allButFive (n m : ℕ) (hn : n ≠ 5) : Physical.existsPath 8 n m ↔ m ≤ eight n := by
  refine ⟨fun h => ?_,fun h => (all8 _ _ h).1⟩
  by_cases wide : 9≤n
  · rw [eight,ite_eq_left wide]
    have b := (exact8 n m wide).mp h
    omega
  interval_cases n
  · exact slim (by decide) h
  · exact slim (by decide) h
  · exact slim (by decide) h
  · exact upper (t:=1) h (by decide +kernel)
  · exact upper (t:=10) h (by decide +kernel)
  · contradiction
  · have b := (Physical.transpose _ _ _).mp h
    exact (ShortSix.complete 8 m).mp b
  · exact (rotated7 8 m (by decide)).mp h
  · exact (board8 m).mp h
#print axioms fullSeven
#print axioms allButFive
end Border

