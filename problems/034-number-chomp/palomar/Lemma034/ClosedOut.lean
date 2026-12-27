module

public import Lemma034.Challenges

@[expose] public section

namespace Chomp.Chain.Arena
open Coin Numbers Box Series

variable {K : Arena} {A B W : Pool} {n m i j d : Nat}

def adjacent (K : Arena) (i j : Nat) :=
  ∃ e,e<K.m ∧ ((i=K.vertex e false ∧ j=K.vertex e true) ∨
    (j=K.vertex e false ∧ i=K.vertex e true))

def closedOut (K : Arena) (A : Pool) (i : Nat) :=
  fun j => A j ∧ j≠i ∧ ¬ K.adjacent i j

/-- Literal Node Kayles. The next available set omits the closed neighborhood. -/
def kayles (K : Arena) : Nat → Pool → Prop
  | 0, _ => False
  | k+1, A => ∃ i,i<K.n ∧ A i ∧ ¬ K.kayles k (K.closedOut A i)

def board (K : Arena) := fun i => i<K.n

def independent (K : Arena) (A : Pool) :=
  ∀ e,e<K.m → A (K.vertex e false) ∨ A (K.vertex e true)

def available (K : Arena) (A : Pool) :=
  fun i => A i ∧ K.independent (drop A i)

theorem full (K : Arena) : K.independent K.board := fun e b => .inl (K.bound e b _)

theorem entire (K : Arena) : K.available K.board=K.board := by
  funext i
  apply propext
  refine ⟨And.left,fun p => ⟨p,fun e h => ?_⟩⟩
  by_cases t : K.vertex e false=i
  · exact .inr ⟨K.bound e h true,fun k => K.simple e h (t.trans k.symm)⟩
  exact .inl ⟨K.bound e h false,t⟩

theorem update (a : K.independent (drop A i)) :
    K.available (drop A i) = K.closedOut (K.available A) i := by
  funext j
  apply propext
  constructor
  · rintro ⟨⟨g,r⟩,u⟩
    refine ⟨⟨g,fun e h => ?_⟩,r,?_⟩
    · exact (u e h).imp (fun x => ⟨x.1.1,x.2⟩) (fun x => ⟨x.1.1,x.2⟩)
    · rintro ⟨e,h,(t|t)⟩
      · exact (u e h).elim (fun x => x.1.2 t.1.symm) (fun x => x.2 t.2.symm)
      · exact (u e h).elim (fun x => x.2 t.1.symm) (fun x => x.1.2 t.2.symm)
  · rintro ⟨⟨g,r⟩,n,u⟩
    refine ⟨⟨g,n⟩,fun e h => ?_⟩
    rcases a e h with p|p
    · by_cases b : K.vertex e false=j
      · have w := (r e h).resolve_left (fun f => f.2 b)
        exact .inr ⟨⟨w.1,fun t => u ⟨e,h,.inr ⟨b.symm,t.symm⟩⟩⟩,w.2⟩
      · exact .inl ⟨p,b⟩
    · by_cases b : K.vertex e true=j
      · have w := (r e h).resolve_right (fun f => f.2 b)
        exact .inl ⟨⟨w.1,fun t => u ⟨e,h,.inl ⟨t.symm,b.symm⟩⟩⟩,w.2⟩
      · exact .inr ⟨p,b⟩

theorem time (u : num K.n A≤n) (v : num K.n A≤m) :
    K.kayles n A ↔ K.kayles m A := by
  induction n generalizing m A with
  | zero =>
    rw [kayles]
    cases m with
    | zero => rfl
    | succ m =>
      rw [kayles]
      exact ⟨False.elim,fun ⟨_,h,w,_⟩ => by have := leastOne h w; omega⟩
  | succ n ih =>
    cases m with
    | zero =>
      rw [kayles,kayles]
      exact ⟨fun ⟨_,h,w,_⟩ => by have := leastOne h w; omega,False.elim⟩
    | succ m =>
      have t (i : Nat) (h : i<K.n) (w : A i) :
          K.kayles n (K.closedOut A i) ↔ K.kayles m (K.closedOut A i) := by
        have := strict_size (U:=A) (V:=K.closedOut A i)
          (fun _ t => t.1) w (fun t => t.2.1 rfl) h
        exact ih (by omega) (by omega)
      rw [kayles,kayles]
      exact ⟨fun ⟨i,h,w,o⟩ => ⟨i,h,w,fun r => o ((t i h w).mpr r)⟩,
        fun ⟨i,h,w,o⟩ => ⟨i,h,w,fun r => o ((t i h w).mp r)⟩⟩

theorem choice (K : Arena) (A : Pool) :
    K.kayles K.n A ↔ ∃ i,i<K.n ∧ A i ∧ ¬K.kayles K.n (K.closedOut A i) := by
  have h : num K.n A≤K.n := Nat.le_trans (count_le (B:=fun _ => True)
    (fun _ _ _ => trivial)) (Nat.le_of_eq (Box.all _))
  rw [time h (show num K.n A≤K.n+1 by omega),kayles]

theorem Plain.must (q : K.Plain W A d) (c : K.game.cold W) : K.independent A := by
  intro e h
  apply Classical.byContradiction
  intro z
  have r := q.bit
  have g : 2*e+d<2*K.m := by omega
  have a : (2*e+d)%2=d := by omega
  refine (K.move W).mp c ⟨ask (2*e+d),g,q.ready _ g,(q.lit _ g).mpr a,
    q.challenged g a ?_⟩
  intro s t
  unfold endAt at t
  rw [show (2*e+d)/2=e by omega] at t
  cases s
  · exact z (.inl t)
  · exact z (.inr t)

theorem Plain.exact (q : K.Plain W A d) (r : K.independent A) :
    K.game.cold W ↔ ¬K.kayles K.n (K.available A) := by
  generalize E : num K.slots W=n
  revert W A d
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A W d q r E
    have ordinary (i : Nat) (p : i<K.n) (h : K.available A i) :
        K.game.cold (K.after W (play i)) ↔
        ¬K.kayles K.n (K.closedOut (K.available A) i) := by
      rw [← update h.2]
      exact ih _ (Nat.lt_of_lt_of_eq
        (smaller (K:=K) (a:=play i) p ((q.shown i p).mpr h.1)) E)
        (q.ordinary p h.1) h.2 rfl
    constructor
    · intro w bad
      obtain ⟨i,p,h,k⟩ := (K.choice _).mp bad
      exact (K.move W).mp w ⟨play i,p,(q.shown i p).mpr h.1,q.set i p h.1,
        (ordinary i p h).mpr k⟩
    · intro w
      apply (K.move W).mpr
      rintro ⟨a,p,x,t,c⟩
      cases a with
      | play i =>
        have e := (q.shown i p).mp x
        have b := (q.ordinary p e).must c
        exact w ((K.choice _).mpr ⟨i,p,⟨e,b⟩,(ordinary i p ⟨e,b⟩).mp c⟩)
      | ask h =>
        have g := (q.lit h p).mp t
        have a : h<2*K.m := p
        rcases r (h/2) (by omega) with e|e
        · exact q.answer (s:=false) a g e c
        · exact q.answer (s:=true) a g e c
      | check h s u =>
        obtain ⟨y,l⟩ := (q.twin p x t).ready t
        have v : K.valid (check h s (!u)) := p
        have d1 := smaller p x
        have d2 := smaller v y
        have o := ih (num K.slots (K.clear W h s u)) (by unfold clear; omega)
          (q.resume p x t) r rfl
        exact (K.move _).mp c ⟨_,v,y,l,o.mpr w⟩

theorem convert (K : Arena) : K.game.cold K.game.allVars ↔ ¬K.kayles K.n K.board := by
  rw [← K.entire]
  exact K.plain.exact K.full

end Chomp.Chain.Arena
