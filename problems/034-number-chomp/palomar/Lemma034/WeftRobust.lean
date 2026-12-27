module

public import Lemma034.WeftSelect

@[expose] public section

namespace Chomp.Repeat
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Marks4 Sparse
variable {R U A B T E W G X Y : Pool} {J h n z x y i j k a b t r w m d : Nat}
variable {Q : Quad} {D : Nat → Quad} {F : Nat → Nat → Nat} {c : Nat → Int} {f : Nat → Nat}
variable {M : Nat → Nat → Int}
variable {P : Bool → Pool}

def palette (R A : Pool) (J h : Nat) (P : Bool → Pool) (t : Nat) :=
  room A ∧ ∀ b i, i<5 → ∃ n B D F M, 3*(t+1)+12<n ∧
    SeriesData R (P b) A B J h n (width i) D F M

theorem robust (supply : palette R A J h P (num (54*J) (target R))) :
    RobustRows R (54*J) h P := by
  classical
  intro x h1 l u v b
  obtain ⟨j0,j',allow⟩ := choices supply.1 (l:=x::l) (by simp; omega)
  obtain ⟨n,B,Bv,F,M,many,sd⟩ := supply.2 b j0 j'
  have cfg := sd.rack (by omega)
  have full := cfg.plane.full
  have posA (i : Nat) (i' : i<n) : 0<(Bv i).a := by
    have := (cfg.atRow i i').low (x:=(Bv i).a) (.inl rfl)
    omega
  let checks := fun z i => reliable R A (54*J) h (Bv i) (F i) z
  let good := admits checks (x::l)
  have many' : 3*(num (54*J) (target R)+1)<num n good := by
    have q (z : Nat) (e : z∈x::l) : num n (fun i => ¬checks z i)≤3 := by
      apply cfg.budget
      · rcases List.mem_cons.mp e with rfl|w
        · exact h1.1
        exact (u _ w).1
      rcases List.mem_cons.mp e with rfl|w
      · exact h1.2.1
      exact (u _ w).2
    have := losses q
    have := splitAll n good
    unfold good at *
    simp only [List.length_cons] at *
    omega
  let m := num n good
  obtain ⟨g,gt,inj⟩ := Marks4.choose good n
  have pick (j : Nat) (e : j<m) :=
    (cfg.atRow _ (gt j e).1).regular.pick full h1.2.2 (show Clean R (54*J) h (Bv (g j)) (F (g j)) x l
      from fun z t => ((gt j e).2 z t).2 (by rw [sd.size _ (gt j e).1];exact allow z t))
  let r (j : Nat) := if e : j<m then (pick j e).choose else 0
  let p (j : Nat) := (Bv (g j)).a+r j
  let q (j : Nat) := (Bv (g j)).b+r j
  have ok (j : Nat) (e : j<m) :
      (r j=0 ∨ r j=(Bv (g j)).w) ∧ pairOK R (P b) (54*J) h x l (p j) (q j) := by
    simp only [p,q,r,dite_eq_left e]
    exact (pick j e).choose_spec
  refine ⟨m,p,q,many',fun j e => (ok j e).2,?_⟩
  intro i _ z
  by_cases pos : 0<i
  · apply Nat.le_trans _ (cfg.budget z pos)
    apply Box.inject (fun j k => g j=k)
    · intro j e s
      have l := (gt j e).1
      exact ⟨_,l,fun h => s (h.1 _ (ok j e).1),rfl⟩
    intro k _ _ j j0 _ t j' j1 _ t'
    exact inj _ _ j0 j1 (t.trans t'.symm)
  have s : num m (separates R p q i)=num m (fun _ => False) := by
    apply counted
    intro j e
    have l := (gt j e).1
    exact ⟨fun t => pos (mismatch (cfg.atRow _ l).regular (posA _ l) (ok j e).1 t).1,False.elim⟩
  rw [s,Garden.zcount _ (fun _ => id)]
  exact Nat.zero_le _
end Chomp.Repeat
