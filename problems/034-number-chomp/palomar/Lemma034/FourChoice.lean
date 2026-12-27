module

public import Lemma034.FourPick

@[expose] public section

namespace Chomp.Marks4
open Numbers Series Fan Exchange Box Spikes Actual Fence Band
variable {R A B E U : Pool} {d h N x y i j k a b p q r t z n w : Nat}
variable {P : Bool → Pool} {l : List Nat} {f : Nat → Nat}
variable {Q : Quad} {Bv : Nat → Quad} {F : Nat → Nat → Nat}

def pairOK (R U : Pool) (d h x : Nat) (l : List Nat) (p q : Nat) :=
  U p ∧ p≠x ∧ p∉l ∧ U q ∧ q≠x ∧ q∉l ∧
  num (d+h) (meet R x l p)%2≠num (d+h) (meet R x l q)%2

theorem Regular.liveRow (v : Regular R U d h Q f) (s : Clean R d h Q f x l)
    (a : corner Q i) : U i ∧ i≠x ∧ i∉l :=
  ⟨(v.usable _ a).1,fun t => (s x (by simp)).skip (t ▸ a),
   fun t => (s i (List.mem_cons_of_mem _ t)).skip a⟩

theorem Regular.pick (v : Regular R U d h Q f) (full : ∀ i, d≤i → R i)
    (e : x≤h) (s : Clean R d h Q f x l) :
    ∃ r, (r=0 ∨ r=Q.w) ∧ pairOK R U d h x l (Q.a+r) (Q.b+r) := by
  have w : ∃ r, (r=0 ∨ r=Q.w) ∧ num (d+h) (meet R x l (Q.a+r))%2 ≠
      num (d+h) (meet R x l (Q.b+r))%2 := by
    have := v.exactOne s full e
    by_cases b : num (d+h) (meet R x l Q.a)%2 ≠ num (d+h) (meet R x l Q.b)%2
    · exact ⟨0,.inl rfl,b⟩
    exact ⟨Q.w,.inr rfl,by omega⟩
  obtain ⟨r,j,t⟩ := w
  have a := v.liveRow s (i:=Q.a+r) (j.elim
      (fun b => .inl (by omega)) (fun b => .inr (.inl (by omega))))
  have b := v.liveRow s (i:=Q.b+r) (.inr (.inr (j.elim
      (fun b => .inl (by omega)) (fun b => .inr (by omega)))))
  exact ⟨r,j,a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2,t⟩

theorem mismatch (v : Regular R U d h Q f) (pos : 0<Q.a)
    (e : i=0 ∨ i=Q.w)
    (g : ¬(link R (Q.a+i) z ↔ link R (Q.b+i) z)) : 0<z ∧ ¬Fits R d h Q f z := by
  refine ⟨?_,fun t => g (t.incidence i e)⟩
  have := v.size
  apply Nat.pos_of_ne_zero
  intro zero
  exact g (iff_of_false (by rintro ⟨_,_,h⟩; omega) (by rintro ⟨_,_,h⟩; omega))
end Chomp.Marks4
