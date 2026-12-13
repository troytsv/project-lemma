module

public import Improved

@[expose] public section

namespace Narrow
open Zebra Finset
abbrev V := Cell 6 13
abbrev I := Fin 75
abbrev Slot := (V × Bool) ⊕ (V × V)

def middle (v : V) : Prop := v.1=2 ∨ v.1=3
instance (v : V) : Decidable (middle v) := by unfold middle; infer_instance
def slot (x y : V) : Slot :=
  if middle x then .inl (x,true) else if middle y then .inl (y,false)
  else if x.1=1 then .inr (x,y) else .inr (y,x)

def inside : Finset (V × Bool) :=
  ((({2,3} : Finset (Fin 6)) ×ˢ univ) ×ˢ univ)
def outer : Finset (V × V) :=
  (({1} : Finset (Fin 6)) ×ˢ (univ : Finset (Fin 13))) |>.biUnion fun x =>
    (({4} : Finset (Fin 6)) ×ˢ (univ : Finset (Fin 13))).filter (Move x) |>.image (fun y => (x,y))
def slots := inside.disjSum outer

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
theorem size : slots.card = 74 := by decide +kernel
theorem ok : ∀ x y : V, Move x y → slot x y ∈ slots := by decide +kernel

variable {f : I → V} {x y z u v : V}
def edge (f : I → V) (i : Fin 74) := slot (f i.castSucc) (f i.succ)
theorem inject (p : IsPath Move f) : Function.Injective (edge f) := by
  intro i j h
  have inj := p.1
  have left (e : f i.castSucc = f j.castSucc) : i=j := Fin.ext (congrArg (@Fin.val 75) (inj e))
  have right (e : f i.succ = f j.succ) : i=j :=
    Fin.ext (Nat.succ.inj (congrArg Fin.val (inj e)))
  have swap (e : f i.castSucc = f j.succ) (d : f i.succ = f j.castSucc) : i=j := by
    have eq1 : i.val = j.val+1 := congrArg (@Fin.val 75) (inj e)
    have eq2 : i.val+1 = j.val := congrArg (@Fin.val 75) (inj d)
    omega
  unfold edge slot at h
  split_ifs at h <;> simp only [Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at h <;>
    first | exact left h.1 | exact right h.1 | exact swap h.1 h.2 |
            exact swap h.2 h.1 | simp_all

theorem used (p : IsPath Move f) {s : Slot} (m : s ∈ slots) :
    ∃ i : Fin 74, edge f i = s := by
  have sub : univ.image (edge f) ⊆ slots := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ok _ _ (p.2 _ _ rfl)
  have eq := eq_of_subset_of_card_le sub (by
    rw [size,card_image_of_injective _ (inject p),card_univ,Fintype.card_fin])
  rw [←eq] at m
  exact (mem_image.mp m).imp (fun i h => h.2)

def Link (f : I → V) (x y : V) := ∃ i j : I,
  f i=x ∧ f j=y ∧ (i.val+1=j.val ∨ j.val+1=i.val)
def Full (f : I → V) (x : V) := ∃ u v, Link f x u ∧ Link f x v ∧ u≠v

theorem Link.rev (e : Link f x y) : Link f y x := by
  obtain ⟨i,j,a,b,c⟩ := e
  exact ⟨j,i,b,a,c.symm⟩

theorem Link.valid (e : Link f x y) (p : IsPath Move f) : Move x y := by
  obtain ⟨i,j,rfl,rfl,h|h⟩ := e
  · exact p.2 _ _ h.symm
  · exact move_symm (p.2 _ _ h.symm)

theorem high (p : IsPath Move f) (m : middle x) : Full f x := by
  have a (b : Bool) : (.inl (x,b) : Slot) ∈ slots := by
    simp [slots,inside,middle] at m ⊢
    exact m
  obtain ⟨i,h⟩ := used p (a true)
  obtain ⟨j,k⟩ := used p (a false)
  have hi : f i.castSucc = x := by
    unfold edge slot at h
    split_ifs at h <;> simp_all
  have hj : f j.succ = x := by
    unfold edge slot at k
    split_ifs at k <;> simp_all
  refine ⟨_,_,⟨i.castSucc,i.succ,hi,rfl,.inl rfl⟩,⟨j.succ,j.castSucc,hj,rfl,.inr rfl⟩,?_⟩
  intro eq
  have eq1 : i.val = j.val+1 := congrArg (@Fin.val 75) (p.1 (hi.trans hj.symm))
  have eq2 : i.val+1 = j.val := congrArg (@Fin.val 75) (p.1 eq)
  omega

theorem outside (p : IsPath Move f) (m : (x,y) ∈ outer) : Link f x y := by
  obtain ⟨i,h⟩ := used p (s:=.inr (x,y)) (by simpa [slots] using m)
  unfold edge slot at h
  split_ifs at h <;> simp at h
  · exact ⟨_,_,h.1,h.2,.inl rfl⟩
  · exact ⟨_,_,h.1,h.2,.inr rfl⟩
end Narrow
