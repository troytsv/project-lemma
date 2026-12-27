module

public import Lemma036.Independent

@[expose] public section

open Finset
namespace LatinGrid
variable {m : ℕ} [NeZero m]

abbrev Route (m : ℕ) := ZMod m × (ZMod m)ˣ

def point (p : Route m) (j : ZMod m) : ZMod m := p.1 + j * p.2

def will (x : ZMod m) : ℕ :=
  if 2*x.val < m then 2*x.val else 2*(m-x.val)-1

def tier (p : Route m) (j : ZMod m) := will (point p j)

theorem will_lt (x : ZMod m) : will x < m := by
  have := x.val_lt
  unfold will
  split <;> omega

theorem will_inj : Function.Injective (will (m := m)) := by
  intro x y h
  have hx := x.val_lt
  have hy := y.val_lt
  apply ZMod.val_injective m
  unfold will at h
  split_ifs at h <;> omega

theorem tier_inj (p : Route m) : Function.Injective (tier p) := by
  intro j l h
  have e : p.1 + j * (p.2:ZMod m) = p.1 + l * (p.2:ZMod m) := will_inj h
  exact p.2.isUnit.mul_left_inj.mp (add_left_cancel e)

theorem tier_lt (p : Route m) (j : ZMod m) : tier p j < m := will_lt _

def initial (m t : ℕ) [NeZero m] := (univ : Finset (ZMod m)).filter fun z => will z < t

theorem initial_bands (t : ℕ) (ht : t ≤ m) : TwoBands (initial m t) := by
  refine ⟨0,(t+1)/2,m-t/2,m, by omega,by omega,by omega,by omega,?_⟩
  ext z
  have hz := z.val_lt
  rw [initial, mem_filter, mem_union, band, band, mem_filter, mem_filter]
  simp only [mem_univ, true_and, will]
  split <;> omega

theorem initial_card (t : ℕ) (ht : t ≤ m) : #(initial m t) = t := by
  have bij : Function.Bijective (fun z : ZMod m => (will z : ZMod m)) := by
    apply Finite.injective_iff_bijective.mp
    intro x y h
    apply will_inj
    have e := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (will_lt _), ZMod.val_natCast_of_lt (will_lt _)] at e
  refine Eq.trans ?_ (card_range t)
  apply card_bij (fun x _ => will x)
  · intro x hx
    exact mem_range.mpr (mem_filter.mp hx).2
  · exact fun _ _ _ _ h => will_inj h
  · intro i hi
    obtain ⟨z,hz⟩ := bij.2 (i:ZMod m)
    have h := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (will_lt z),
      ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le ht)] at h
    exact ⟨z,mem_filter.mpr ⟨mem_univ z,h.trans_lt (mem_range.mp hi)⟩,h⟩

end LatinGrid
