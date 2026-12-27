module

public import Proof.Turning
public import Proof.Upper

@[expose] public section

namespace Thin
open Zebra Finset

def Middle {r n : ℕ} (z : Cell (3*r+1) n) := r ≤ z.1.val ∧ z.1.val ≤ 2*r

variable {r n m : ℕ} {f : Fin m → Cell (3*r+1) n}

theorem rich_band (hr : 3≤r) (hn : 0<n) (S : Finset (Cell (3*r+1) n))
    (sub : S ⊆ band r n) (large : (band r n).card ≤ S.card+1) : MixedSet S shade := by
  by_cases all : band r n ⊆ S
  · exact band_mixed hr hn _ 0 (fun _ h _ => all h)
  obtain ⟨v,hv,miss⟩ := not_subset.mp all
  have small : S ⊆ (band r n).erase v :=
    fun _ h => mem_erase.mpr ⟨fun e => miss (e ▸ h),sub h⟩
  have e := eq_of_subset_of_card_le small (by rw [card_erase_of_mem hv]; omega)
  apply band_mixed hr hn S v.1.val
  intro x hx ne
  rw [e]
  exact mem_erase.mpr ⟨fun t => ne (congrArg (fun z : Cell (3*r+1) n => z.1.val) t),hx⟩

/-- At the closed bound every middle square occurs and exactly two jumps
    stay within the middle. The last-to-first jump is counted. -/
theorem closed_shape (hr : 3≤r) (hn : 0<n)
    (p : IsPath (Leap r) f) (c : Closes (Leap r) f) (tight : m+2=2*(r+1)*n) :
    (∀ x : Cell (3*r+1) n, Middle x → ∃ i, f i = x) ∧
      ∃ i j : Fin m, i ≠ j ∧ ∀ l : Fin m,
        (Middle (f l) ∧ Middle (f (turn l))) ↔ l=i ∨ l=j := by
  have pos := c.1
  have H := equal_cover (c:=true) (by omega) p (fun _ => c) band_hit shade shade_flip
    (rich_band hr hn) (by rw [band_card,← Nat.mul_assoc 2]; exact tight)
  obtain ⟨a,k,_⟩ := H
  obtain ⟨i,j,d,e⟩ := card_eq_two.mp k
  refine ⟨fun x h => a x ((mem_band x).2 h),i,j,d,?_⟩
  intro l
  have t : l ∈ pairs (band r n) f ↔ _ := in_pairs
  rw [e,mem_insert,mem_singleton,mem_band,mem_band] at t
  exact t.symm

/-- At the open bound, both endpoints are exterior. Every middle square
    occurs, and a single adjacent pair lies entirely in the middle. -/
theorem open_shape (hr : 3≤r) (hn : 0<n) (p : IsPath (Leap r) f)
    (tight : m=2*(r+1)*n) :
    (∀ x : Cell (3*r+1) n, Middle x → ∃ i, f i = x) ∧
    (∀ i : Fin m, i.val=0 ∨ i.val+1=m → ¬ Middle (f i)) ∧
    ∃ k : Fin m, k.val+1<m ∧ ∀ i : Fin m,
      (Middle (f i) ∧ Middle (f (turn i))) ↔ i=k := by
  have pos : 0<m := tight ▸ Nat.mul_pos (by omega) hn
  have H := equal_cover (c:=false) pos p (by simp) band_hit shade shade_flip
    (fun S t h => rich_band hr hn S t (by exact Nat.le_trans h (Nat.le_succ _)))
    (by rw [band_card,← Nat.mul_assoc 2]; exact tight)
  obtain ⟨a,t,b⟩ := H
  obtain ⟨k,e⟩ := card_eq_one.mp t
  have ends (i : Fin m) (h : i.val=0 ∨ i.val+1=m) : ¬ Middle (f i) := by
    rw [Middle,← mem_band]
    rcases h with h|h
    · let j : Fin m := ⟨m-1,by omega⟩
      have l : j.val+1=m := by dsimp [j]; omega
      rw [show i=turn j from Fin.ext (h.trans (turn_last j l).symm)]
      exact (b rfl j l).2
    exact (b rfl i h).1
  have one (i : Fin m) : (Middle (f i) ∧ Middle (f (turn i))) ↔ i=k := by
    have u : i ∈ pairs (band r n) f ↔ _ := in_pairs
    rw [e,mem_singleton,mem_band,mem_band] at u
    exact u.symm
  have endNe : k.val+1≠m := fun h => ends k (.inr h) ((one k).2 rfl).1
  exact ⟨fun x h => a x ((mem_band x).2 h),ends,k,by omega,one⟩

end Thin
