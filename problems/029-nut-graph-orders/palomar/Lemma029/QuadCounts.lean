module

public import Lemma029.QuadMoves

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Quad

def shared {X Y : Type} [Fintype Y] (C : X → Y → Bool) (x y : X) : ℕ :=
  ∑ p, if C x p && C y p then 1 else 0

def flip {X Y : Type} (C : X → Y → Bool) (y : Y) (x : X) := C x y
def meet (x y : L) : Bool := decide (shared flag x y = 4)
def close (x y : Q) : Bool := decide (shared (flip flag) x y = 2)
def rel {X : Type} (R : X → X → Bool) : Rel X := fun x y => R x y

theorem shared_sym {X Y : Type} [Fintype Y] (C : X → Y → Bool) (x y : X) :
    shared C x y = shared C y x := by
  unfold shared
  apply sum_congr rfl
  intro p _
  rw [Bool.and_comm]

theorem meet_sym (x y : L) : meet x y = meet y x := by
  rw [meet,shared_sym];rfl

theorem close_sym (x y : Q) : close x y = close y x := by
  rw [close,shared_sym];rfl

theorem Sym.commonX (a : Sym) (x y : L) : shared flag (a.x x) (a.x y) = shared flag x y := by
  unfold shared
  rw [← Equiv.sum_comp a.y]
  simp only [a.ok]

theorem Sym.commonY (a : Sym) (x y : Q) :
    shared (flip flag) (a.y x) (a.y y) = shared (flip flag) x y := by
  unfold shared flip
  rw [← Equiv.sum_comp a.x]
  simp only [a.ok]

theorem Sym.line (a : Sym) (x y : L) : meet (a.x x) (a.x y) = meet x y := by
  unfold meet; simp only [a.commonX]

theorem Sym.form (a : Sym) (x y : Q) : close (a.y x) (a.y y) = close x y := by
  unfold close; simp only [a.commonY]

theorem saved :
    shared flag 0 0 = 16 ∧ shared flag 0 1 = 4 ∧ shared flag 0 21 = 1 ∧
    shared (flip flag) 0 0 = 10 ∧ shared (flip flag) 0 1 = 2 ∧ shared (flip flag) 0 17 = 0 ∧
    flag 0 0 = true ∧ flag 0 16 = false := by decide +kernel

theorem xdiag (x : L) : shared flag x x = 16 := by
  obtain ⟨a,h⟩ := line x
  rw [← a.commonX x x,h,saved.1]

theorem ydiag (y : Q) : shared (flip flag) y y = 10 := by
  obtain ⟨a,h⟩ := form y
  rw [← a.commonY y y,h,saved.2.2.2.1]

theorem xoff (x y : L) (ne : x ≠ y) : shared flag x y = 4 ∨ shared flag x y = 1 := by
  obtain ⟨a,h,k⟩ := lines x y
  rw [← a.commonX x y,h]
  rcases k with k|k|k
  · exact (ne (a.x.injective (h.trans k.symm))).elim
  · exact .inl (k.symm ▸ saved.2.1)
  · exact .inr (k.symm ▸ saved.2.2.1)

theorem yoff (x y : Q) (ne : x ≠ y) :
    shared (flip flag) x y = 2 ∨ shared (flip flag) x y = 0 := by
  obtain ⟨a,h,k⟩ := forms x y
  rw [← a.commonY x y,h]
  rcases k with k|k|k
  · exact (ne (a.y.injective (h.trans k.symm))).elim
  · exact .inl (k.symm ▸ saved.2.2.2.2.1)
  · exact .inr (k.symm ▸ saved.2.2.2.2.2.1)

theorem onX {x y : L} (e : meet x y) : ∃ a : Sym, a.x x = 0 ∧ a.x y = 1 := by
  obtain ⟨a,h,k⟩ := lines x y
  rw [← a.line,h,meet] at e
  refine ⟨a,h,?_⟩
  rcases k with k|k|k
  · rw [k,saved.1] at e; contradiction
  · exact k
  · rw [k,saved.2.2.1] at e; contradiction

theorem onY {x y : Q} (e : close x y) : ∃ a : Sym, a.y x = 0 ∧ a.y y = 1 := by
  obtain ⟨a,h,k⟩ := forms x y
  rw [← a.form,h,close] at e
  refine ⟨a,h,?_⟩
  rcases k with k|k|k
  · rw [k,saved.2.2.2.1] at e; contradiction
  · exact k
  · rw [k,saved.2.2.2.2.2.1] at e; contradiction

theorem onI {x : L} {y : Q} (e : flag x y) : ∃ a : Sym, a.x x = 0 ∧ a.y y = 0 := by
  obtain ⟨a,h,k⟩ := pairs x y
  refine ⟨a,h,k.resolve_right (fun f => ?_)⟩
  rw [← a.ok,h,f,saved.2.2.2.2.2.2.2] at e; contradiction
end Quad

end NutInc
