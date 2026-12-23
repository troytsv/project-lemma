module

public import Lemma029.QuadData

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Quad

structure Sym where
  x : Equiv.Perm L
  y : Equiv.Perm Q
  ok : ∀ i j, flag (x i) (y j) = flag i j

namespace Sym

def id : Sym := ⟨Equiv.refl _,Equiv.refl _,fun _ _ => rfl⟩
def turn (k : Fin 5) : Sym :=
  ⟨⟨left k,left k,(inverse k).1,(inverse k).1⟩,
   ⟨right k,right k,(inverse k).2,(inverse k).2⟩,check k⟩

def inv (a : Sym) : Sym :=
  ⟨a.x.symm,a.y.symm,fun i j => by
    simpa only [Equiv.apply_symm_apply] using (a.ok (a.x.symm i) (a.y.symm j)).symm⟩

def mul (a b : Sym) : Sym :=
  ⟨a.x.trans b.x,a.y.trans b.y,fun i j => (b.ok _ _).trans (a.ok i j)⟩
end Sym

def next (cert : ℕ × ℕ) (i : ℕ) := pick 5 cert.2 i
def level (cert : ℕ × ℕ) (i : ℕ) := byte cert.1 i

theorem descend {n : ℕ} (cert : ℕ × ℕ) (step : Fin 5 → Fin n → Fin n)
    (ok : Fin 5 → Prop) (done P : Fin n → Prop)
    (audit : ∀ i, done i ∨ (ok (next cert i) ∧ level cert (step (next cert i) i) < level cert i))
    (finish : ∀ i, done i → P i)
    (back : ∀ k i, ok k → P (step k i) → P i) : ∀ i, P i := by
  intro i
  induction i using WellFounded.induction (measure (fun i : Fin n => level cert i)).wf with
  | h i ih =>
    rcases audit i with t|⟨ok',d⟩
    · exact finish i t
    · exact back _ i ok' (ih _ d)

theorem line : ∀ i, ∃ a : Sym, a.x i = 0 := by
  apply descend goL left (fun _ => True) (fun i => i=0)
  · decide +kernel
  · exact fun i h => ⟨.id,h⟩
  · rintro k i _ ⟨a,h⟩; exact ⟨(Sym.turn k).mul a,h⟩

theorem form : ∀ i, ∃ a : Sym, a.y i = 0 := by
  apply descend goR right (fun _ => True) (fun i => i=0)
  · decide +kernel
  · exact fun i h => ⟨.id,h⟩
  · rintro k i _ ⟨a,h⟩; exact ⟨(Sym.turn k).mul a,h⟩

theorem atL : ∀ i, ∃ a : Sym, a.x 0 = 0 ∧ (a.x i = 0 ∨ a.x i = 1 ∨ a.x i = 21) := by
  apply descend fixLL left (fun k => left k 0 = 0) (fun i => i=0 ∨ i=1 ∨ i=21)
  · decide +kernel
  · exact fun i h => ⟨.id,rfl,h⟩
  · rintro k i hk ⟨a,p,h⟩
    exact ⟨(Sym.turn k).mul a,(congrArg a.x hk).trans p,h⟩

theorem atQ : ∀ i, ∃ a : Sym, a.y 0 = 0 ∧ (a.y i = 0 ∨ a.y i = 1 ∨ a.y i = 17) := by
  apply descend fixRR right (fun k => right k 0 = 0) (fun i => i=0 ∨ i=1 ∨ i=17)
  · decide +kernel
  · exact fun i h => ⟨.id,rfl,h⟩
  · rintro k i hk ⟨a,p,h⟩
    exact ⟨(Sym.turn k).mul a,(congrArg a.y hk).trans p,h⟩

theorem atFlag : ∀ i, ∃ a : Sym, a.x 0 = 0 ∧ (a.y i = 0 ∨ a.y i = 16) := by
  apply descend fixLR right (fun k => left k 0 = 0) (fun i => i=0 ∨ i=16)
  · decide +kernel
  · exact fun i h => ⟨.id,rfl,h⟩
  · rintro k i hk ⟨a,p,h⟩
    exact ⟨(Sym.turn k).mul a,(congrArg a.x hk).trans p,h⟩

theorem lines (i j : L) : ∃ a : Sym, a.x i = 0 ∧ (a.x j = 0 ∨ a.x j = 1 ∨ a.x j = 21) := by
  obtain ⟨a,h⟩ := line i
  obtain ⟨b,g,m⟩ := atL (a.x j)
  exact ⟨a.mul b,(congrArg b.x h).trans g,m⟩

theorem forms (i j : Q) : ∃ a : Sym, a.y i = 0 ∧ (a.y j = 0 ∨ a.y j = 1 ∨ a.y j = 17) := by
  obtain ⟨a,h⟩ := form i
  obtain ⟨b,g,m⟩ := atQ (a.y j)
  exact ⟨a.mul b,(congrArg b.y h).trans g,m⟩

theorem pairs (i : L) (j : Q) : ∃ a : Sym, a.x i = 0 ∧ (a.y j = 0 ∨ a.y j = 16) := by
  obtain ⟨a,h⟩ := line i
  obtain ⟨b,g,m⟩ := atFlag (a.y j)
  exact ⟨a.mul b,(congrArg b.x h).trans g,m⟩
end Quad

end NutInc
