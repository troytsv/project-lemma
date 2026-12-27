module

public import Lemma034.WeftSeries

@[expose] public section

namespace Chomp.Repeat
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Marks4 Sparse
variable {R U A B T E W G X Y : Pool} {J h n z x y i j k a b t r w m d : Nat}
variable {Q : Quad} {D : Nat → Quad} {F : Nat → Nat → Nat} {c : Nat → Int} {f : Nat → Nat}
variable {M : Nat → Nat → Int}
variable {l : List Nat} {g : Nat → Pool}

def admits (g : Nat → Pool) (l : List Nat) : Pool := fun i => ∀ z ∈ l, g z i

theorem losses (p : ∀ z ∈ l, num n (fun i => ¬g z i)≤k) :
    num n (fun i => ¬admits g l i)≤k*l.length := by
  induction l with
  | nil =>
    rw [Garden.zcount _ (fun i a => a (by intro z t; cases t))]
    exact Nat.zero_le _
  | cons x l ih =>
    have s := p x (by simp)
    have t := ih (fun y h => p y (List.mem_cons_of_mem _ h))
    simp only [List.length_cons,Nat.mul_succ]
    refine Nat.le_trans (doubleBound
      (A:=fun i => ¬g x i) (V:=fun i => ¬admits g l i) ?_) (by omega)
    intro i _ h
    by_cases j : g x i
    · exact .inr fun u => h fun y a => (List.mem_cons.mp a).elim
        (fun e => e.symm ▸ j) (fun e => u y e)
    exact .inl j

def width (i : Nat) := 10+2*i

def room (A : Pool) := ∀ x y, A x → A y → x<y → x+10≤y

theorem singleGap (a : room A) (z : Nat) :
    singular 5 (fun i => ¬clear A (width i) z) := by
  intro i j u v h g
  have e (i : Nat) (p : ¬clear A (width i) z) : ∃ x, A x ∧ z=x+width i :=
    Classical.byContradiction fun t => p (fun x b c => t ⟨_,b,c⟩)
  obtain ⟨x,q,r⟩ := e _ h
  obtain ⟨y,t,l⟩ := e _ g
  unfold width at r l
  have := a _ _ q t
  have := a _ _ t q
  omega

theorem choices (a : room A) (v : l.length≤4) :
    ∃ i, i<5 ∧ ∀ z ∈ l, clear A (width i) z := by
  let test := fun z i => clear A (width i) z
  have g := losses (l:=l) (g:=test) (k:=1) (n:=5) (fun z _ => oneCost (singleGap a z))
  have := splitAll 5 (admits test l)
  have p : num 5 (admits test l)≠0 := by omega
  exact Fan.nonempty p

end Chomp.Repeat
