import DMarkCheck
namespace Current.Lens
open Interval Watch
noncomputable section
variable {i j k n q u v w x y z h b g r : Nat} {P Q : Pos}

variable {p l r : Table} {a : Action} {t f e : Nat} {d : Role}

structure Link (a : Action) (t : Nat) (d : Role) (p l r : Table) : Prop where
  link : ∃ f, clear t ∧ clear f ∧ Aligned a f p l r ∧ Includes f p.mix l.mix r.mix ∧
    Part a t f d p l r 0 p.n

def clean (t : Nat) := hop t false 0==0 && hop t false 1==1 && hop t true 0==0 && hop t true 1==1

theorem clearOf (h : clean t=true) : clear t := by
  simp only [clean,Bool.and_eq_true,beq_iff_eq] at h
  rintro (_|_)
  · exact ⟨h.1.1.1,h.1.1.2⟩
  exact ⟨h.1.2,h.2⟩

theorem linkOk (c : clean t=true) (d₁ : clean f=true)
    (b : align a f p l r i=true) (e : sums f p.mix l.mix r.mix j=true)
    (v : Part a t f d p l r 0 p.n) : Link a t d p l r := by
  refine ⟨f,clearOf c,clearOf d₁,aligned b,included (j:=j) (clearOf d₁) ?_,v⟩
  intro k _ w u
  have t := fromEach e w
  rw [Bool.and_eq_true] at t
  cases u
  · exact t.1
  exact t.2

inductive Tracks (t : Nat) (P : Pos) : Table → List Tile → Script → Prop
 | stop {p : Table} : closing p t=true → Tracks t P p [] []
 | next {p l r : Table} {a : Action} {u : Tile} {w : List Tile} {k : Script} : Link a u.t u.d p l r →
    Tracks t P (if feed P u then r else l) w k → Tracks t P p (u::w) (offer a (feed P u) k)

def Reads (p : Table) (V : Nat → Prop) (c : Script) (t : Nat) :=
  (¬V 0) ∧ V 1 ∧
  (∀ i x y z, sumRel p.mix i x y z=true → (V z ↔ V x ∨ V y)) ∧
  (∀ i o u v, viewed p i o u v=true → (V v ↔ finish t o c u=1))

theorem advance {c : Script} {V : Nat → Prop} {b : Bool}
    (x : clear f) (y : Aligned a f p l r) (z : Includes f p.mix l.mix r.mix)
    (h : Reads (if b then r else l) V c t) :
    Reads p (fun k=>V (hop f b k)) (offer a b c) t := by
  refine ⟨by dsimp only;rw [(x b).1];exact h.1,by dsimp only;rw [(x b).2];exact h.2.1,?_,?_⟩
  · intro i u v w g
    obtain ⟨_,m⟩ := z i u v w g b
    rw [show (if b then r.mix else l.mix)=(if b then r else l).mix by cases b <;> rfl] at m
    exact h.2.2.1 _ _ _ _ m
  intro i o u v g
  obtain ⟨_,m⟩ := y i o u v g b
  rw [unfoldFinish]
  exact h.2.2.2 _ _ _ _ m

end
end Current.Lens

