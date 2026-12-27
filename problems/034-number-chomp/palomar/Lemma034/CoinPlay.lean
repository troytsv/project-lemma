module

public import Lemma034.Census

@[expose] public section

/- A vertex with an even number of surviving incidences is playable.
A loop counts once. Each non-loop edge contributes one at each end. -/

namespace Chomp.Chain.Graph
open Numbers Box Series

variable {G : Graph} {W : Pool} {i j k n m : Nat}

def touching (G : Graph) (i j : Nat) := G.edge i j ∨ G.edge j i
noncomputable def degree (G : Graph) (W : Pool) (i : Nat) :=
  num G.n fun j => W j ∧ G.touching i j

def can (G : Graph) : Nat → Pool → Prop
  | 0, _ => False
  | k+1, W => ∃ i,i<G.n ∧ W i ∧ G.degree W i%2=0 ∧ ¬G.can k (drop W i)

def cold (G : Graph) (W : Pool) := ¬G.can G.n W

theorem fuel (u : num G.n W≤n) (v : num G.n W≤m) : G.can n W ↔ G.can m W := by
  induction n generalizing m W with
  | zero =>
    rw [can]
    cases m with
    | zero => rfl
    | succ m =>
      rw [can]
      exact ⟨False.elim,fun ⟨_,h,w,_⟩ => by have := leastOne h w; omega⟩
  | succ n ih =>
    cases m with
    | zero =>
      rw [can,can]
      exact ⟨fun ⟨_,h,w,_⟩ => by have := leastOne h w; omega,False.elim⟩
    | succ m =>
      have t (i : Nat) (h : i<G.n) (w : W i) :
          G.can n (drop W i) ↔ G.can m (drop W i) := by
        have := strip h w (B:=drop W i) (fun _ => Iff.rfl)
        exact ih (by omega) (by omega)
      rw [can,can]
      exact ⟨fun ⟨i,h,w,a,o⟩ => ⟨i,h,w,a,fun r => o ((t i h w).mpr r)⟩,
        fun ⟨i,h,w,a,o⟩ => ⟨i,h,w,a,fun r => o ((t i h w).mp r)⟩⟩

theorem play (G : Graph) (W : Pool) :
    G.cold W ↔ ¬∃ i,i<G.n ∧ W i ∧ G.degree W i%2=0 ∧ G.cold (drop W i) := by
  have h : num G.n W≤G.n := Nat.le_trans (count_le (A:=W) (B:=fun _ => True)
    (n:=G.n) (fun _ _ _ => trivial)) (Nat.le_of_eq (Box.all _))
  unfold cold
  rw [fuel h (show num G.n W≤G.n+1 by omega),can]

end Chomp.Chain.Graph
