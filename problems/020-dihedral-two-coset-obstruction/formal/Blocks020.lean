import Batch020
import OneOverlapWords020
import OneOverlapLeaf020

namespace OneOverlap020.Certificate
open Words Radix

def Block (p a b bound : Nat) (ws : List Nat) (r seed : Nat) : Prop :=
  ∀ x ∈ words bound ws r seed, ∀ y < modulus p,
    (x : ZMod (modulus p))*y = 1 → leafPass p a b x y = false

def AllBelow (f : Nat → Prop) : Nat → Prop
  | 0 => True
  | n+1 => AllBelow f n ∧ f n

theorem at_below (f : Nat → Prop) (n : Nat) (h : AllBelow f n) {i : Nat} (hi : i < n) : f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases h with ⟨ht,hf⟩
    by_cases he : i=n
    · simpa [he] using hf
    · exact ih ht (by omega)

theorem block_cons {p a b bound w r seed : Nat} {ws : List Nat}
    (h : AllBelow (fun i => Block p a b bound ws (r-i) (seed+i*w)) (min bound r+1)) :
    Block p a b bound (w::ws) r seed := by
  intro x hx
  obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp hx
  exact at_below _ _ h (List.mem_range.mp hi) x hmem

private theorem capacity {bound r seed x : Nat} {ws : List Nat}
    (hx : x ∈ words bound ws r seed) : r ≤ ws.length*bound := by
  induction ws generalizing r seed with
  | nil => by_cases h : r = 0 <;> simp_all [words]
  | cons w ws ih =>
    obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hx
    have he := List.mem_range.mp hi
    have := ih hm
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem block_empty {p a b bound r seed : Nat} {ws : List Nat}
    (h : ws.length*bound < r) : Block p a b bound ws r seed := by
  intro x hx
  exact (Nat.not_le_of_gt h (capacity hx)).elim

private theorem mem_zero {bound seed x : Nat} {ws : List Nat} (hx : x ∈ words bound ws 0 seed) : x=seed := by
  induction ws generalizing seed with
  | nil => simpa [words] using hx
  | cons w ws ih =>
    obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hx
    have hi' : i = 0 := by have := List.mem_range.mp hi; simp_all
    subst i
    exact ih (by simpa using hm)

def fastWords (bound : Nat) : List Nat → Nat → Nat → List Nat
  | [], r, seed => if r == 0 then [seed] else []
  | w::ws, r, seed => if r == 0 then [seed] else
    if r > (ws.length+1)*bound then [] else
    if ws.isEmpty then (if r ≤ bound then [seed+r*w] else []) else
    (List.range (min bound r+1)).flatMap fun i => fastWords bound ws (r-i) (seed+i*w)

private theorem fast_complete {bound r seed x : Nat} {ws : List Nat} (hx : x ∈ words bound ws r seed) :
    x ∈ fastWords bound ws r seed := by
  induction ws generalizing r seed with
  | nil => simpa [fastWords, words] using hx
  | cons w ws ih =>
    by_cases h0 : r=0
    · subst r; simpa [fastWords] using mem_zero hx
    have hc := capacity hx
    simp only [List.length_cons] at hc
    rw [fastWords]
    simp only [beq_iff_eq, h0, ↓reduceIte, Nat.not_lt.mpr hc]
    obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hx
    cases ws with
    | nil =>
      have hh := List.mem_range.mp hi
      by_cases hr : r-i=0
      · have hxe : x=seed+i*w := by simpa [words,hr] using hm
        have hir : i=r := by omega
        subst i
        simpa [show r ≤ bound by omega] using hxe
      · simp [words,hr] at hm
    | cons v vs =>
      exact List.mem_flatMap.mpr ⟨i,hi,ih hm⟩

theorem block_checked {p a b bound r seed : Nat} {ws : List Nat} (ds : List Nat) (z : Nat)
    (hd : ∀ d ∈ ds, 1 < d ∧ d ∣ modulus p)
    (hc : scan (modulus p) ds (leafPass p a b) z (fastWords bound ws r seed) 1 = some 1) :
    Block p a b bound ws r seed := by
  intro x hx
  exact (scan_sound ds hd _ z _ 1 1 hc).2 x (fast_complete hx)

end OneOverlap020.Certificate

