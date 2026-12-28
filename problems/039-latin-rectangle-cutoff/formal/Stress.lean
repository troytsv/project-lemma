import Boundary

open Finset
namespace LatinGrid

/-- Local checks at small artificial bin sizes. Neither width is the
large-parameter width in the existence theorem. -/
def mini : Strip 9 2 := ⟨3,by decide,by decide,by decide,by decide⟩
def oddTail : Strip 19 4 := ⟨3,by decide,by decide,by decide,by decide⟩

def posNine (i : Fin 4) (x : Fin 9) : Fin 9 :=
  ⟨(x.val + i.val + 1) % 9, Nat.mod_lt _ (by decide)⟩

theorem nine_read :
    (∀ i x y, posNine i x = posNine i y → x = y) ∧
    (∀ x i j, posNine i x = posNine j x → i = j) := by decide

noncomputable def nineRows (i : Fin 4) : Equiv.Perm (Fin 9) :=
  Equiv.ofBijective (posNine i)
    (Finite.injective_iff_bijective.mp (fun _ _ h => nine_read.1 i _ _ h))

theorem shared_ok (u : Coin 2) : ¬ mini.overflow nineRows (fun _ => u) := by
  rintro ⟨x,d,hd⟩
  let S := univ.filter fun i => mini.land u (nineRows i x) = d
  have inj : Function.Injective (fun i => nineRows i x) :=
    fun _ _ h => nine_read.2 x _ _ h
  have sub : S.image (fun i => nineRows i x) ⊆ univ.filter (fun p => mini.land u p = d) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  have hh := card_le_card sub
  rw [card_image_of_injective _ inj,mini.land_card] at hh
  exact hd.not_ge hh

def varied : Fin 4 → Coin 2 := ![0,1,1,0]

theorem split_bad : mini.overflow nineRows varied ∧
    (univ.filter (fun i => mini.land (varied i) (nineRows i 0) = 1)).card = 4 ∧
    mini.len 1 = 2 := by
  have e : (univ.filter (fun i => mini.land (varied i) (posNine i 0) = 1)).card = 4 := by decide
  have l : mini.len 1 = 2 := by decide
  exact ⟨⟨0,1,lt_of_eq_of_lt l ((by decide : 2 < 4).trans_eq e.symm)⟩,e,l⟩

theorem flap_read :
    List.map (fun u => (oddTail.land u 4).val) [0,1,2,3,4,5,6,7] =
      [0,0,0,1,1,1,1,1] ∧
    List.map (fun u => (oddTail.land u 7).val) [0,1,2,3,4,5,6,7] =
      [2,2,2,1,1,1,1,1] ∧
    (∀ u, (oddTail.land u 11).val = 2 ∧ (oddTail.land u 12).val = 3) ∧
    oddTail.len 3 = 7 := by decide

/-- Deleting q on the left would include a 3 by 2 board. -/
theorem missing_factor :
    (3:ℕ) ≤ (4-1)*(2-1) ∧ ¬ (4:ℕ)*3 ≤ (4-1)*(2-1) ∧
      ¬ Nonempty (LatinRectangle.Rectangle 3 2) := by
  refine ⟨by decide,by decide,?_⟩
  rintro ⟨R⟩
  have hc := Fintype.card_le_of_injective _ (R.distinctColumns 0)
  rw [Fintype.card_fin,Fintype.card_fin] at hc
  exact (by decide : ¬(3:ℕ) ≤ 2) hc

end LatinGrid
