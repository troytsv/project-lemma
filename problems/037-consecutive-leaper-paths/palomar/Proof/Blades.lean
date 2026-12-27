/- An interior visit lies between two distinct neighbours. Two such
   visits cannot use the same unordered pair, except on a four-cycle. -/
module

public import Proof.SquareNames

@[expose] public section
namespace Thin.Square
open Zebra Finset

variable {m : ℕ} {V : Type} {e : V → V → Prop} {f : Fin m → V} {c : Bool}

def prev (i : Fin m) : Fin m := ⟨if i.val=0 then m-1 else i.val-1, by split <;> omega⟩

theorem prev_inj : Function.Injective (@prev m) := by
  intro x y h
  have a := congrArg Fin.val h
  simp only [prev] at a; apply Fin.ext
  split_ifs at a <;> omega

theorem orderPrev (i : Fin m) :
    (prev i).val+1=i.val ∨ ((prev i).val+1=m ∧ i.val=0) := by
  simp only [prev]; split <;> omega

theorem orderNext (i : Fin m) :
    i.val+1=(turn i).val ∨ (i.val+1=m ∧ (turn i).val=0) := by
  simp only [turn]; split <;> omega

theorem distinct (hm : 5≤m) (i : Fin m) : prev i ≠ turn i := by
  intro e
  have l := orderPrev i
  have h := orderNext i
  rw [e] at l
  omega

theorem crossed_pair (hm : 5≤m) {i j : Fin m}
    (h : prev i=turn j) (k : turn i=prev j) : False := by
  have a := orderPrev i
  have b := orderNext i
  have d := orderPrev j
  have f := orderNext j
  rw [h] at a
  rw [k] at b
  omega

def interior (c : Bool) (i : Fin m) := c=true ∨ (i.val≠0 ∧ i.val+1<m)

open scoped Classical in
noncomputable def used (c : Bool) (f : Fin m → V) (P : V → Prop) :=
  univ.filter (fun i => interior c i ∧ P (f i))

@[simp] theorem used_at {P : V → Prop} {i} : i ∈ used c f P ↔ interior c i ∧ P (f i) := by
  classical
  simp [used]

theorem neighbors (t : IsPath e f) (z : c=true → Closes e f) {i} (h : interior c i) :
    e (f (prev i)) (f i) ∧ e (f i) (f (turn i)) := by
  constructor
  · rcases orderPrev i with d|⟨d,g⟩
    · exact t.2 _ _ d.symm
    exact (z (h.resolve_right (fun b => b.1 g))).2 _ _ d g
  rcases orderNext i with d|⟨d,g⟩
  · exact t.2 _ _ d.symm
  exact (z (h.resolve_right (fun b => by omega))).2 _ _ d g

def Matches (f : Fin m → V) (i : Fin m) (x y : V) :=
  (f (prev i)=x ∧ f (turn i)=y) ∨ (f (turn i)=x ∧ f (prev i)=y)

theorem match_unique (hm : 5≤m) (t : IsPath e f) {i j : Fin m} {x y : V}
    (u : Matches f i x y) (v : Matches f j x y) : i=j := by
  rcases u with ⟨u₁,u₂⟩|⟨u₁,u₂⟩ <;> rcases v with ⟨v₁,v₂⟩|⟨v₁,v₂⟩
  · exact prev_inj (t.1 (u₁.trans v₁.symm))
  · exact False.elim (crossed_pair hm (t.1 (u₁.trans v₁.symm)) (t.1 (u₂.trans v₂.symm)))
  · exact False.elim (crossed_pair hm (t.1 (u₂.trans v₂.symm)) (t.1 (u₁.trans v₁.symm)))
  exact turn_inj (t.1 (u₁.trans v₁.symm))

theorem injection_cost {W : Type} [DecidableEq V] (F : W → V) (inj : Function.Injective F)
    (S : Finset V) (T : Finset W) (ok : ∀ i∈T, F i ∈ S) : T.card ≤ S.card := by
  have sub : T.image F ⊆ S := by
    intro y h
    obtain ⟨i,v,rfl⟩ := mem_image.mp h
    exact ok i v
  simpa only [card_image_of_injective _ inj] using card_le_card sub

theorem pair_cost (hm : 5≤m) (t : IsPath e f) (Y : Finset V) (b : V → V) (T : Finset (Fin m))
    (ok : ∀ i∈T, ∃ x∈Y, Matches f i x (b x)) : T.card ≤ Y.card := by
  classical
  let D : V → Fin m := fun x => if h : ∃ i, Matches f i x (b x) then h.choose else ⟨0,by omega⟩
  have sub : T ⊆ Y.image D := by
    intro i hi
    obtain ⟨x,h,k⟩ := ok i hi
    apply mem_image.mpr
    refine ⟨x,h,?_⟩
    have w : ∃ j, Matches f j x (b x) := ⟨i,k⟩
    exact match_unique hm t (by simp only [D,dite_eq_left w];exact w.choose_spec) k
  exact (card_le_card sub).trans card_image_le

end Thin.Square
