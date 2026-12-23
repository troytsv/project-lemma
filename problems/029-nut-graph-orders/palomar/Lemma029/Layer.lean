module

public import Mathlib.Tactic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Nut19

def around {n : ℕ} (f : ZMod n → ℝ) (i : ZMod n) : ℝ := f (i-1) + f (i+1)
def tri (f : Fin 3 → ℝ) : ℝ := f 0 + f 1 + f 2
def rowS (f : Fin 4 → Fin 4 → ℝ) (u : Fin 4) : ℝ := f u 0 + f u 1 + f u 2 + f u 3
def colS (f : Fin 4 → Fin 4 → ℝ) (v : Fin 4) : ℝ := f 0 v + f 1 v + f 2 v + f 3 v
def totalS (f : Fin 4 → Fin 4 → ℝ) : ℝ := rowS f 0 + rowS f 1 + rowS f 2 + rowS f 3

theorem rook_constant (z : Fin 4 → Fin 4 → ℝ) (c : ℝ)
    (h : ∀ u v, rowS z u + colS z v - 2*z u v = c) :
    ∀ u v, z u v = z 0 0 := by
  have hr (u : Fin 4) : rowS z u = rowS z 0 := by
    have e0 := h u 0
    have e1 := h u 1
    have e2 := h u 2
    have e3 := h u 3
    have a0 := h 0 0
    have a1 := h 0 1
    have a2 := h 0 2
    have a3 := h 0 3
    unfold rowS at *
    linarith only [e0,e1,e2,e3,a0,a1,a2,a3]
  have hc (v : Fin 4) : colS z v = colS z 0 := by
    have e0 := h 0 v
    have e1 := h 1 v
    have e2 := h 2 v
    have e3 := h 3 v
    have a0 := h 0 0
    have a1 := h 1 0
    have a2 := h 2 0
    have a3 := h 3 0
    unfold colS at *
    linarith only [e0,e1,e2,e3,a0,a1,a2,a3]
  intro u v
  linarith only [h u v,h 0 0,hr u,hc v]

def nearL {n : ℕ} (x : ZMod n → Fin 3 → ℝ) (i : ZMod n) (u : Fin 3) : ℝ :=
  around (fun j => x j u) i
def nearR {n : ℕ} (y : ZMod n → Fin 4 → Fin 4 → ℝ) (i : ZMod n) (u v : Fin 4) : ℝ :=
  around (fun j => y j u v) i

def equations {n : ℕ} (x : ZMod n → Fin 3 → ℝ) (y : ZMod n → Fin 4 → Fin 4 → ℝ) : Prop :=
  (∀ i u, tri (nearL x i) - nearL x i u + totalS (y i) = 0) ∧
  (∀ i u v, rowS (nearR y i) u + colS (nearR y i) v - 2*nearR y i u v + tri (x i) = 0)

theorem solve_equations {n : ℕ}
    (injCycle : ∀ f : ZMod n → ℝ, (∀ i, around f i = 0) → ∀ i, f i = 0)
    (harmonic : ∀ f : ZMod n → ℝ, (∀ i, f (i-2) + f (i+2) = 2*f i) → ∀ i, f i = f 0)
    {x : ZMod n → Fin 3 → ℝ} {y : ZMod n → Fin 4 → Fin 4 → ℝ}
    (eqs : equations x y) :
    ∃ c : ℝ, (∀ i u, x i u = -4*c) ∧ (∀ i u v, y i u v = c) := by
  obtain ⟨hl,hr⟩ := eqs
  have hx (i : ZMod n) (u : Fin 3) : x i u = x i 0 := by
    have t := injCycle (fun j => x j u - x j 0) (fun j => by
      have H : nearL x j u = nearL x j 0 := by linarith only [hl j u,hl j 0]
      dsimp [nearL, around] at H ⊢
      linarith only [H]) i
    linarith only [t]
  have hy (i : ZMod n) (u v : Fin 4) : y i u v = y i 0 0 := by
    have t := injCycle (fun j => y j u v - y j 0 0) (fun j => by
      have H := rook_constant (nearR y j) (-tri (x j))
        (fun s t => by linarith only [hr j s t]) u v
      dsimp [nearR, around] at H ⊢
      linarith only [H]) i
    linarith only [t]
  have he1 (i : ZMod n) : 2*(x (i-1) 0 + x (i+1) 0) + 16*y i 0 0 = 0 := by
    have h := hl i 0
    simp only [tri, nearL, around, totalS, rowS, hx, hy] at h
    linarith only [h]
  have he2 (i : ZMod n) : x i 0 = -2*(y (i-1) 0 0 + y (i+1) 0 0) := by
    have h := hr i 0 0
    simp only [tri, nearR, around, rowS, colS, hx, hy] at h
    linarith only [h]
  have flat := harmonic (fun i => y i 0 0) (fun i => by
    have h := he1 i
    rw [he2,he2] at h
    rw [show i-1-1=i-2 by ring,show i+1+1=i+2 by ring,
      show i-1+1=i by ring,show i+1-1=i by ring] at h
    linarith only [h])
  refine ⟨y 0 0 0, ?_, ?_⟩
  · intro i u
    rw [hx i u,he2,flat (i-1),flat (i+1)]
    ring
  · intro i u v
    exact (hy i u v).trans (flat i)

end Nut19
