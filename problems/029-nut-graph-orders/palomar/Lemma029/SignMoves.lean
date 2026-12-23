module

public import Lemma029.SignRows

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Binary

variable {A : Type} [AddCommGroup A] [Fintype A]
variable {Q : A → Bit} {r : ℝ}

def switchAt (Q : A → Bit) (z x : A) : A :=
  if Q (x+z) = Q x then x+z else x

theorem twice (h : Form Q r) (z : A) :
    Function.Involutive (switchAt Q z) := by
  intro x
  by_cases a : Q (x+z) = Q x
  · simp [switchAt,a,add_assoc,h.two]
  · simp [switchAt,a]

def flipAt (h : Form Q r) (z : A) : Equiv.Perm A := (twice h z).toPerm

private theorem oneBit :
    ∀ a b c d e f g : Bit, a+b=(c+d)+(e+f)+g → g≠0 → c=d → e≠f → a=b := by
  decide +kernel

theorem keeps (h : Form Q r) (z : A) (nz : Q z ≠ 0) :
    preserves (linked Q) (flipAt h z) := by
  intro x y
  change Q (switchAt Q z x + switchAt Q z y) ≠ 0 ↔ Q (x+y) ≠ 0
  have one (i j : A) (u : Q (i+z) = Q i) (v : Q (j+z) ≠ Q j) :
      Q (i+j+z) = Q (i+j) := oneBit _ _ _ _ _ _ _ (h.quad i j z) nz u v
  unfold switchAt
  split <;> rename_i a <;> split <;> rename_i b
  · rw [add_add_add_comm,h.two,add_zero]
  · rw [add_right_comm,one x y a b]
  · rw [add_comm x (y+z),add_right_comm,one y x b a,add_comm y x]
  · rfl

theorem moveTo (h : Form Q r) (x w : A) (hx : Q x ≠ 0) (hw : Q w ≠ 0)
    (hstep : Q (w+x) ≠ 0) :
    ∃ e : Equiv.Perm A, preserves (linked Q) e ∧ e 0 = 0 ∧ e x = w := by
  refine ⟨flipAt h (w+x),keeps h _ hstep,?_,?_⟩
  · change switchAt Q (w+x) 0 = 0
    simp [switchAt,h.base,hstep]
  · change switchAt Q (w+x) x = w
    have eq : x + (w+x) = w := by rw [add_comm w,← add_assoc,h.two,zero_add]
    have t : ∀ i j : Bit, i≠0 → j≠0 → i=j := by decide +kernel
    rw [switchAt,eq,ite_eq_left (t _ _ hw hx)]

theorem fromOrigin (h : Form Q r) (hr : r<0) {x y : A} (hx : Q x ≠ 0) (hy : Q y ≠ 0) :
    ∃ e : Equiv.Perm A, preserves (linked Q) e ∧ e 0 = 0 ∧ e x = y := by
  obtain ⟨w,hw,wx,wy⟩ := bridge h hr hx hy
  obtain ⟨p,hp,pz,px⟩ := moveTo h x w hx hw wx
  obtain ⟨q,hq,qz,qy⟩ := moveTo h y w hy hw wy
  refine ⟨p.trans q.symm,?_,?_,?_⟩
  · intro i j; rw [Equiv.trans_apply,Equiv.trans_apply,← hq]
    simp only [Equiv.apply_symm_apply,hp _ _]
  · rw [Equiv.trans_apply,pz,q.symm_apply_eq]; exact qz.symm
  · rw [Equiv.trans_apply,px,q.symm_apply_eq]; exact qy.symm

theorem slide (h : Form Q r) (x : A) : preserves (linked Q) (Equiv.addRight x) := by
  intro i j
  simp only [Equiv.coe_addRight,linked,add_add_add_comm i x j x,h.two,add_zero]

theorem polarGood (h : Form Q r) (hr : r<0) :
    Good (linked Q) (((Fintype.card A:ℝ)-r)/2) := by
  have t : (0:ℝ) ≤ Fintype.card A := by positivity
  refine ⟨fun {i j} e => by simpa only [linked,add_comm j i] using e,by linarith,?_,
    linkReg h,linkInj h hr⟩
  intro i j k l a b
  obtain ⟨p,hp,pz,px⟩ := fromOrigin h hr (x:=i+j) (y:=k+l) a b
  refine ⟨((Equiv.addRight i).trans p).trans (Equiv.addRight k),?_,?_,?_⟩
  · intro x y
    simp only [Equiv.trans_apply,slide h _ _ _,hp _ _]
  · simp [h.two,pz]
  · simp only [Equiv.trans_apply,Equiv.coe_addRight,add_comm j i,px]
    rw [add_right_comm,h.two,zero_add]

end Binary

end NutInc
