module

public import RailEdge

@[expose] public section

namespace Splice
open Zebra Finset

theorem labels {n : ℕ} : 2*n+2*(reps n).card ≤
    (((univ : Finset (Cell 8 n)).image paint).erase 0).card := by
  let A := bundle 1 6 (univ : Finset (Fin n))
  let B := bundle 0 7 (reps n)
  have a (x) (h : x ∈ A) : x.1.val=1 ∨ x.1.val=6 := by
    simp only [A,bundle,mem_product,mem_insert,mem_singleton,Fin.ext_iff,mem_univ,and_true] at h
    exact h
  have b (x) (h : x ∈ B) : (x.1.val=0 ∨ x.1.val=7) ∧ kept n x.2.val := by
    simp only [B,bundle,reps,mem_product,mem_insert,mem_singleton,Fin.ext_iff,mem_filter,mem_univ,true_and] at h
    exact h
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro x h k
    have := a x h
    have := (b x k).1
    omega
  let tag (x : Cell 8 n) := if x.1.val=0 then 1 else if x.1.val=7 then 2 else if x.1.val=1 then 3 else 4
  have info (x) (hx : x ∈ A ∪ B) :
      paint x = 4*x.2.val + tag x ∧ (x.1.val=1 ∨ x.1.val=6 ∨ x.1.val=0 ∨ x.1.val=7) := by
    rcases mem_union.mp hx with h|h
    · rcases a x h with v|v <;> simp [paint,tag,v] <;> omega
    · obtain ⟨v,k⟩ := b x h
      rcases v with v|v <;> simp [paint,rail,tag,v,k] <;> omega
  have inj : Set.InjOn (paint (n:=n)) ↑(A ∪ B) := by
    intro x hx y hy eq
    obtain ⟨p,r⟩ := info x hx
    obtain ⟨q,s⟩ := info y hy
    rw [p,q] at eq
    apply Prod.ext <;> apply Fin.ext <;> unfold tag at eq <;> split_ifs at eq <;> omega
  have sub : (A ∪ B).image paint ⊆ ((univ : Finset (Cell 8 n)).image paint).erase 0 := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    refine mem_erase.mpr ⟨?_,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
    rw [(info x hx).1]
    unfold tag
    split_ifs <;> omega
  have z := card_le_card sub
  rw [card_image_of_injOn inj,card_union_of_disjoint dis] at z
  unfold A B at z
  rwa [bundle_size 1 6 _ (by decide),bundle_size 0 7 _ (by decide),card_univ,Fintype.card_fin] at z

theorem holes {n m : ℕ} (hn : 9 ≤ n) (h : HasZebraPath 8 n m) :
    m + 2*bonus n ≤ 8*n + 1 := by
  obtain ⟨f,p⟩ := h
  have e := separator_bound p paint (edge hn)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at e
  have a := margin hn
  have b := zeros (n:=n)
  have c := labels (n:=n)
  omega

theorem exact8 (n m : ℕ) (hn : 9 ≤ n) :
    Physical.existsPath 8 n m ↔
    m + (if n%6=3 then 9 else if n%6=2 ∨ n%6=4 then 8 else 7) ≤ 8*n := by
  constructor
  · intro h
    have c := holes hn ((Physical.sameDomain _ _ _).mp h)
    unfold bonus at c
    by_cases r : n%6=2 ∨ n%6=4
    · have b := (eight_marked n m (by omega) r).mp h
      split_ifs <;> omega
    · split_ifs at * <;> omega
  · intro h
    apply (all8 n m ?_).1
    rw [eight,ite_eq_left hn]
    omega

theorem exact7 (n m : ℕ) (hn : 8 ≤ n) :
    Physical.existsPath 7 n m ↔ m ≤ 6*n := seven_exact n m (.inl hn)

theorem rotated8 (n m : ℕ) (hn : 9 ≤ n) :
    Physical.existsPath n 8 m ↔
    m + (if n%6=3 then 9 else if n%6=2 ∨ n%6=4 then 8 else 7) ≤ 8*n :=
  (Physical.transpose _ _ _).trans (exact8 n m hn)

theorem rotated7 (n m : ℕ) (hn : 8 ≤ n) :
    Physical.existsPath n 7 m ↔ m ≤ 6*n :=
  (Physical.transpose _ _ _).trans (exact7 n m hn)

#print axioms labels
#print axioms holes
#print axioms exact8
#print axioms exact7
#print axioms rotated8
#print axioms rotated7
end Splice

