module

public import Separator
public import Bridge

@[expose] public section


namespace Zebra.Six
open Finset
variable {n : ℕ}

/-- 0 on the separator, 1 through 4 on the chains, then one label per isolated cell. -/
def label (x : Cell 6 n) : ℕ :=
  let i := x.1.val
  let j := x.2.val
  if i = 2 ∨ i = 3 then 0
  else if i = 0 then 5 + j
  else if i = 5 then 5 + n + j
  else 1 + (j + if i = 1 then 0 else 2) % 4

theorem separates : Separates Move (@label n) := by
  intro a b h
  let d := fun (u v : ℕ) => max u v - min u v
  change (d a.1.val b.1.val = 2 ∧ d a.2.val b.2.val = 3) ∨
    (d a.1.val b.1.val = 3 ∧ d a.2.val b.2.val = 2) at h
  unfold d at h
  by_cases ha : a.1.val = 2 ∨ a.1.val = 3
  · exact .inl (by simp [label,ha])
  by_cases hb : b.1.val = 2 ∨ b.1.val = 3
  · exact .inr (.inl (by simp [label,hb]))
  right; right
  have pairs : (a.1.val = 1 ∧ b.1.val = 4) ∨ (a.1.val = 4 ∧ b.1.val = 1) := by omega
  rcases pairs with ⟨i,j⟩ | ⟨i,j⟩ <;> simp [label,i,j] <;> omega

theorem zeros : (univ.filter (fun x : Cell 6 n => label x = 0)).card = 2*n := by
  have e : (univ.filter (fun x : Cell 6 n => label x = 0)) =
      ({2,3} : Finset (Fin 6)) ×ˢ (univ : Finset (Fin n)) := by
    ext ⟨i,j⟩
    simp only [mem_filter,mem_univ,true_and,mem_product,and_true,mem_insert,mem_singleton]
    fin_cases i <;> simp [label]
  rw [e,card_product,card_univ,Fintype.card_fin,show ({2,3} : Finset (Fin 6)).card = 2 by decide]

theorem nonzero (hn : 2 ≤ n) : 2*n+4 ≤ ((univ.image (@label n)).erase 0).card := by
  have sub : Icc 1 (2*n+4) ⊆ ((univ.image (@label n)).erase 0) := by
    intro k hk
    obtain ⟨lo,hi⟩ := mem_Icc.mp hk
    refine mem_erase.mpr ⟨by omega,mem_image.mpr ?_⟩
    by_cases small : k ≤ 4
    · rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with h | h | h | h
      · exact ⟨(1,⟨0,by omega⟩),mem_univ _,by simp [label,h]⟩
      · exact ⟨(1,⟨1,by omega⟩),mem_univ _,by simp [label,h]⟩
      · exact ⟨(4,⟨0,by omega⟩),mem_univ _,by simp [label,h]⟩
      · exact ⟨(4,⟨1,by omega⟩),mem_univ _,by simp [label,h]⟩
    by_cases first : k ≤ n+4
    · exact ⟨(0,⟨k-5,by omega⟩),mem_univ _,by simp [label]; omega⟩
    · exact ⟨(5,⟨k-5-n,by omega⟩),mem_univ _,by simp [label]; omega⟩
  have e := card_le_card sub
  rw [Nat.card_Icc] at e
  omega

theorem upper (hn : 2 ≤ n) {m : ℕ} (p : HasZebraPath 6 n m) : m + 3 ≤ 6*n := by
  obtain ⟨f,h⟩ := p
  have b := separator_bound h label separates
  rw [zeros,show Fintype.card (Cell 6 n) = 6*n by simp [Cell]] at b
  have c := nonzero hn
  omega

theorem maximum (q : ℕ) :
    IsGreatest {m | HasZebraPath 6 (20+12*q) m} (117+72*q) := by
  refine ⟨Strip.attained q,?_⟩
  intro m hm
  have h := upper (n:=20+12*q) (by omega) (m:=m) hm
  omega

theorem possible (q m : ℕ) : HasZebraPath 6 (20+12*q) m ↔ m ≤ 117+72*q := by
  obtain ⟨f,hf⟩ := Strip.attained q
  exact ⟨fun h => (maximum q).2 h, fun h => ⟨_,path_shorten h hf⟩⟩

#print axioms separates
#print axioms zeros
#print axioms nonzero
#print axioms upper
#print axioms maximum
#print axioms possible
end Zebra.Six
