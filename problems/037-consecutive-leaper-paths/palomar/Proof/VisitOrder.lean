module

public import Proof.VisitKeys
public import Proof.Coordinates

@[expose] public section

namespace Thin.Loss
open Zebra Fold

variable {r d n m : ℕ} {a : Int} {f : Fin m → Cell (3*r+1) n}

/-- Neither endpoint of the exceptional jump of this tone is outer. -/
def Unused (d : ℕ) (f : Fin m → Cell (3*r+1) n) (k : Fin m) (a : Int) :=
  ∀ i : Fin m, i=k ∨ i=turn k → (tone (f i) : Int)=a → ¬ outer r d (f i).2.val

/-- Zero for missing keys, actual visit number otherwise. -/
theorem clock (X : Dot → Fin m → Prop)
    (inj : ∀ x i j, X x i → X x j → i=j) :
    ∃ t : Dot → Int, (∀ x i, X x i → t x=(i.val : Int)+1) ∧
      (∀ x, 0<t x → ∃ i, X x i) := by
  have label (x : Dot) : ∃ v : Int, (∀ i, X x i → v=(i.val : Int)+1) ∧
      (0<v → ∃ i, X x i) := by
    by_cases hit : ∃ i, X x i
    · obtain ⟨i,hi⟩ := hit
      refine ⟨(i.val : Int)+1,?_,fun _ => ⟨i,hi⟩⟩
      intro j hj
      rw [inj x i j hi hj]
    exact ⟨0,fun i h => (hit ⟨i,h⟩).elim,fun h => False.elim (by omega)⟩
  exact ⟨fun x => Classical.choose (label x),fun x => (Classical.choose_spec (label x)).1,
    fun x => (Classical.choose_spec (label x)).2⟩

theorem backwards {x y : Cell (3*r+1) n} (e : Leap r x y) : Leap r y x :=
  jump_symm (r:=r) (x:=(x.1.val,x.2.val)) (y:=(y.1.val,y.2.val)) e

/-- Both predecessor and successor are genuine path visits. The artificial
    last-to-first successor is never used here. -/
theorem beside_visit (p : IsPath (Leap r) f)
    (ends : ∀ i : Fin m, i.val=0 ∨ i.val+1=m → ¬ Middle (f i))
    {k : Fin m} (one : ∀ i : Fin m, (Middle (f i) ∧ Middle (f (turn i))) ↔ i=k)
    (i : Fin m) (hi : Middle (f i)) (safe : ¬ (i=k ∨ i=turn k)) (u : Bool) :
    ∃ j : Fin m, Leap r (f i) (f j) ∧ ¬ Middle (f j) ∧
      (j.val : Int)+1=(i.val : Int)+1+signed u := by
  have br : ¬ (i.val=0 ∨ i.val+1=m) := fun h => ends i h hi
  cases u with
  | false =>
    let j : Fin m := ⟨i.val-1,by omega⟩
    have next : i.val=j.val+1 := by dsimp only [j]; omega
    have b : turn j=i := Fin.ext ((turn_val j (by omega)).trans next.symm)
    refine ⟨j,backwards (p.2 j i next),?_,?_⟩
    · intro h
      have e := (one j).1 ⟨h,by rwa [b]⟩
      exact safe (.inr (b.symm.trans (congrArg turn e)))
    change (j.val : Int)+1=(i.val : Int)+1+(-1)
    omega
  | true =>
    have next := turn_val i (by omega)
    refine ⟨turn i,p.2 _ _ next,fun h => safe (.inl ((one i).1 ⟨hi,h⟩)),?_⟩
    change ((turn i).val : Int)+1=(i.val : Int)+1+1
    omega

theorem outer_separation (hd : d=1 ∨ d=2) (hn : n=3*r+1+d)
    {x y : Cell (3*r+1) n} (hx : Middle x) (hy : Middle y) (e : Leap r x y)
    (ox : outer r d x.2.val) : ¬ outer r d y.2.val := by
  have b := x.2.isLt
  have c := y.2.isLt
  unfold Middle at hx hy
  unfold Leap Gap at e
  unfold outer at ox ⊢
  omega

theorem unused_family (hd : d=1 ∨ d=2) (hn : n=3*r+1+d) (p : IsPath (Leap r) f)
    (k : Fin m) (next : k.val+1<m) (pair : Middle (f k) ∧ Middle (f (turn k))) :
    ∃ a : Int, (0≤a ∧ a≤1) ∧ Unused d f k a := by
  have e := p.2 k _ (turn_val k next)
  have flip := tone_flip e
  by_cases o : outer r d (f k).2.val
  · refine ⟨tone (f (turn k)),⟨by omega,by omega⟩,?_⟩
    intro i h t
    rcases h with h | h
    · rw [h] at t
      omega
    rw [h]
    exact outer_separation hd hn pair.1 pair.2 e o
  refine ⟨tone (f k),⟨by omega,by omega⟩,?_⟩
  intro i h t
  rcases h with h | h
  · rwa [h]
  rw [h] at t
  omega

end Thin.Loss
