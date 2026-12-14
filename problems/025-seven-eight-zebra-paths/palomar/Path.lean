module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section


namespace Zebra

abbrev Cell (h w : ℕ) := Fin h × Fin w

def zebraDistance (a b : ℕ) : ℕ := max a b - min a b

/-- Either signed coordinate permutation of the zebra move. -/
def Move {h w : ℕ} (a b : Cell h w) : Prop :=
  (zebraDistance a.1.val b.1.val=2 ∧ zebraDistance a.2.val b.2.val=3) ∨
  (zebraDistance a.1.val b.1.val=3 ∧ zebraDistance a.2.val b.2.val=2)

instance {h w : ℕ} : DecidableRel (@Move h w) := fun a b => by unfold Move; infer_instance

theorem move_symm {h w : ℕ} {a b : Cell h w} : Move a b → Move b a := by
  intro h; simpa only [Move,zebraDistance,max_comm,min_comm] using h

def IsPath {V : Type*} {m : ℕ} (adj : V → V → Prop) (f : Fin m → V) : Prop :=
  Function.Injective f ∧ ∀ i j : Fin m, j.val=i.val+1 → adj (f i) (f j)

def HasZebraPath (h w m : ℕ) : Prop := ∃ f : Fin m → Cell h w, IsPath Move f

/-- The extra vertex connects to each board square and closes an open path. -/
def augmented {V : Type*} (adj : V → V → Prop) : Option V → Option V → Prop
  | none, none => False
  | some a, some b => adj a b
  | _, _ => True

instance {V : Type*} (adj : V → V → Prop) [DecidableRel adj] : DecidableRel (augmented adj) := by
  rintro (_|a) (_|b) <;> dsimp [augmented] <;> infer_instance

theorem aug_symm {V : Type*} {adj : V → V → Prop} (hs : ∀ ⦃a b⦄, adj a b → adj b a) :
    ∀ ⦃a b⦄, augmented adj a b → augmented adj b a := by
  rintro (_|a) (_|b) h
  · exact h
  · exact h
  · exact h
  · exact hs h

def close {V : Type*} {m : ℕ} (f : Fin m → V) (t : ZMod (m+1)) : Option V :=
  if h : t.val<m then some (f ⟨t.val,h⟩) else none

theorem close_inj {V : Type*} {m : ℕ} {f : Fin m → V} (hi : Function.Injective f) :
    Function.Injective (close f) := by
  intro a b he
  have h1:= a.val_lt; have h2:=b.val_lt
  apply ZMod.val_injective
  unfold close at he
  split at he <;> split at he
  · exact congrArg (Fin.val : Fin m → ℕ) (hi (Option.some.inj he))
  · contradiction
  · contradiction
  · omega

theorem close_none {V : Type*} {m : ℕ} (f : Fin m → V) : close f (m : ZMod (m+1))=none := by
  simp [close,ZMod.val_natCast_of_lt (show m<m+1 by omega)]

theorem close_some {V : Type*} {m : ℕ} (f : Fin m → V) (i : Fin m) :
    close f (i.val : ZMod (m+1)) = some (f i) := by
  have hi := i.isLt
  simp [close,ZMod.val_natCast_of_lt (show i.val<m+1 by omega),hi]

theorem close_adj {V : Type*} {m : ℕ} (hm : 0<m) {f : Fin m → V}
    {A : V → V → Prop} (h : IsPath A f) (i : ZMod (m+1)) :
    augmented A (close f i) (close f (i+1)) := by
  have hi := i.val_lt
  have hval : (i+1).val = (i.val+1)%(m+1) := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (show 1<m+1 by omega)]
  by_cases hnext : i.val+1<m
  · have h' : (i+1).val = i.val+1 := by rw [hval,Nat.mod_eq_of_lt (by omega)]
    simp only [close, dite_eq_left (show i.val<m by omega), dite_eq_left (show (i+1).val<m by omega), augmented]
    exact h.2 _ _ h'
  · by_cases hcur : i.val<m
    · have h' : (i+1).val=m := by rw [hval, show i.val+1=m by omega,Nat.mod_eq_of_lt (by omega)]
      simp [close,hcur,show ¬ (i+1).val<m by omega,augmented]
    · have h' : (i+1).val=0 := by rw [hval,show i.val+1=m+1 by omega,Nat.mod_self]
      simp [close,hcur,show (i+1).val<m by omega,augmented]

theorem path_shorten {V : Type*} {m t : ℕ} (h : m ≤ t) {f : Fin t → V}
    {adj : V → V → Prop} (hp : IsPath adj f) :
    IsPath adj (fun i : Fin m => f (Fin.castLE h i)) :=
  ⟨fun _ _ e => Fin.ext (congrArg (Fin.val : Fin t → ℕ) (hp.1 e)),fun _ _ e => hp.2 _ _ e⟩

end Zebra
