module

public import Lemma034.CoinLabels

@[expose] public section

namespace Chomp.Chain.Arena
open Coin Numbers Box Series

variable {K : Arena} {a b : Coin} {i j h k : Nat}
  {s t u v : Bool} {W : Pool}

theorem switched (p : K.valid a) (q : K.valid b) (e : a≠b) (w : K.live W b)
    (y : K.on a b) : K.up (K.after W b) a ↔ ¬ K.up W a := by
  rw [face p q e w]
  simp only [y,not_true_eq_false,iff_false]

theorem sameFace (p : K.valid a) (q : K.valid b) (e : a≠b) (w : K.live W b)
    (n : ¬K.on a b) : K.up (K.after W b) a ↔ K.up W a := by
  rw [face p q e w]
  simp [n]

structure Twins (K : Arena) (W : Pool) (h : Nat) (s : Bool) : Prop where
  ok : h<2*K.m
  gone : ¬K.live W (play (K.endAt h s))
  here : ∀ u,K.live W (check h s u)
  one : K.up W (check h s false) ↔ ¬K.up W (check h s true)

def clear (K : Arena) (W : Pool) (h : Nat) (s u : Bool) :=
  K.after (K.after W (check h s u)) (check h s (!u))

theorem Twins.ready (q : K.Twins W h s)
    (a : K.up W (check h s u)) :
    K.live (K.after W (check h s u)) (check h s (!u)) ∧
    K.up (K.after W (check h s u)) (check h s (!u)) := by
  have p : K.valid (check h s (!u)) := q.ok
  have r : K.valid (check h s u) := q.ok
  have e : check h s (!u) ≠ check h s u := by cases u <;> simp
  refine ⟨(still p r W).mpr ⟨q.here _,e⟩,
    (switched p r e (q.here _) rfl).mpr ?_⟩
  cases u
  · exact q.one.mp a
  · exact fun b => q.one.mp b a

theorem stays (q : K.Twins W h s) (p : K.valid a) (u : Bool) :
    K.live (K.clear W h s u) a ↔
      K.live W a ∧ ∀ b,a≠check h s b := by
  have r : K.valid (check h s u) := q.ok
  have t : K.valid (check h s (!u)) := q.ok
  rw [clear,still p t,still p r]
  constructor
  · rintro ⟨⟨x,l⟩,m⟩
    exact ⟨x,fun b => by cases u <;> cases b <;> first | exact l | exact m⟩
  · exact fun ⟨x,l⟩ => ⟨⟨x,l u⟩,l (!u)⟩

theorem repeats (q : K.Twins W h s) (p : K.valid a)
    (l : K.up W (check h s u)) (g : K.live (K.clear W h s u) a) :
    K.up (K.clear W h s u) a ↔ K.up W a := by
  obtain ⟨old,e⟩ := (stays q p u).mp g
  have t : K.on a (check h s u) ↔ K.on a (check h s (!u)) := by
    cases a with
    | play i =>
      have ne : i≠K.endAt h s := fun f => q.gone (f ▸ old)
      simp [on,ne]
    | ask k => rfl
    | check k b w => rfl
  have r : K.valid (check h s u) := q.ok
  have t' : K.valid (check h s (!u)) := q.ok
  rw [clear,face p t' (e _) (q.ready l).1, face p r (e _) (q.here _), t]
  by_cases d : K.on a (check h s (!u))
  · simp [d]
  · simp [d]

theorem persists (q : K.Twins W h s) (l : K.up W (check h s u))
    (y : K.Twins W k t) (z : K.live (K.clear W h s u) (check k t v)) :
    K.Twins (K.clear W h s u) k t := by
  have old := (stays q (a:=check k t v) y.ok u).mp z
  have j (b : Bool) : K.live (K.clear W h s u) (check k t b) := by
    apply (stays q (a:=check k t b) y.ok u).mpr
    refine ⟨y.here b,?_⟩
    intro w e
    cases e
    exact old.2 _ rfl
  refine ⟨y.ok,fun a => y.gone a.1.1,j,?_⟩
  rw [repeats q (a:=check k t false) y.ok l (j false),
      repeats q (a:=check k t true) y.ok l (j true)]
  exact y.one

def matched (K : Arena) (W : Pool) :=
  ∀ a,K.valid a → K.live W a → K.up W a →
    ∃ h s b,a=check h s b ∧ K.Twins W h s

theorem paired (p : K.matched W) : K.game.cold W := by
  generalize E : num K.slots W=n
  revert W
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W p E
    apply (K.move W).mpr
    rintro ⟨a,v,b,l,c⟩
    obtain ⟨h,s,u,rfl,t⟩ := p a v b l
    obtain ⟨w,r⟩ := t.ready l
    have g : K.valid (check h s (!u)) := t.ok
    have d := smaller v b
    have e := smaller g w
    apply (K.move _).mp c
    refine ⟨_,g,w,r,ih (num K.slots (K.clear W h s u)) (by unfold clear;omega) ?_ rfl⟩
    intro x i j k
    obtain ⟨m,z,f,rfl,t'⟩ := p x i ((stays t i u).mp j).1 ((repeats t i l j).mp k)
    exact ⟨m,z,f,rfl,persists t l t' j⟩

end Chomp.Chain.Arena
