import RegionCount
import Pairs
import StrandField

namespace Interval.Strand
noncomputable section

variable {a c x y b e : Nat} {P Q : Board} {Z : Mark}

theorem sustained (P : Board) (I J : Mark) (n : Nat)
    (all : ∀ Q, I Q → (∀ x, Q x → x<n) ∧ ¬J Q ∧
      ∀ x, Q x → J (cut a c Q x) ∨
        ∃ y, cut a c Q x y ∧ (I (duo a c Q x y) ∨ Loss a c J (duo a c Q x y)))
    (p : I P) : Loss a c J P := by
  induction h : count P n using Nat.strongRecOn generalizing P with
  | ind k ih =>
    obtain ⟨bound,f,r⟩ := all P p
    refine .all f ?_
    intro x t
    rcases r x t with g|⟨y,u,d|d⟩
    · exact .exit g
    · refine .pick u ?_
      have red : count (duo a c P x y) n < count P n :=
        size_down (fun _ z => z.1.1) t (fun z => z.1.2 (.inl rfl)) n (bound x t)
      exact ih _ (h ▸ red) _ d rfl
    exact .pick u d

theorem dropTwo (lx : b≤x) (rx : x<e) (ly : b≤y) (ry : y<e)
    (px : P x) (py : P y) (d : x≠y) (l : e≤b+a) :
    pop (duo a c P x y) b e + 2 = pop P b e := by
  have t : cut a c P x y := ⟨py,by unfold D;omega⟩
  have h : pop (cut a c P x) b e + 1 = pop P b e := by
    apply popDrop lx rx px
    intro z u v
    unfold cut;apply and_congr_right;intro _;unfold D;omega
  have k : pop (duo a c P x y) b e + 1 = pop (cut a c P x) b e := by
    apply popDrop ly ry t
    intro z u v;unfold duo;rw [show cut a c (cut a c P x) y z =
      (cut a c P x z ∧ ¬D a c y z) from rfl]
    apply and_congr_right;intro _;unfold D;omega
  omega

theorem eraser (l : b≤c) (u : P c ∨ (∀ z, e≤z → P z → False))
    (px : P x) (lx : b≤x) (rx : x<c+1)
    (ev : pop P b (c+1)%2=0) :
    ∃ y, b≤y ∧ y<c+1 ∧ P y ∧ x≠y ∧ (x=c ∨ y=c ∨ ∀ z, e≤z → P z → False) := by
  by_cases h : x=c ∨ ∀ z, e≤z → P z → False
  · obtain ⟨y,L,U,p,d⟩ := popOther lx rx px ev
    exact ⟨y,L,U,p,Ne.symm d,h.imp_right (fun j => .inr j)⟩
  exact ⟨c,l,by omega,u.resolve_right (fun k => h (.inr k)),fun b => h (.inl b),.inr (.inl rfl)⟩

theorem quitZero (s : Size a c) (t : P (a-1)) : mark a (cut a c P 0) := by
  have := s.bound;have := s.line
  exact .inl ⟨fun z => z.2 (.inl rfl),t,by unfold D;omega⟩

structure Plain (a c : Nat) (P : Board) : Prop where
  shape : ∀ z, P z → z≤c ∨ z=a-1 ∨ (2*a-c+1≤z ∧ z<2*a)
  pin : P 0 ↔ P (a-1)
  low : P 0 → ¬P 1 ∧ ¬P 2
  top : P c ∨ (∀ z, 2*a-c+1≤z → P z → False)
  bottom : pop P 1 (c+1)%2=0
  ceil : pop P (2*a-c+1) (2*a)%2=0

theorem Plain.safe (_s : Size a c) (q : Plain a c P) : ¬mark a P := by
  rintro (⟨f,t⟩|⟨p,⟨nt,_⟩|⟨w,_⟩⟩)
  · exact f (q.pin.mpr t)
  · exact nt (q.pin.mp p)
  exact w (iff_of_false (q.low p).1 (q.low p).2)

theorem Plain.returnAt (s : Size a c) (q : Plain a c P) (p : P x)
    (e : x=0 ∨ x=a-1) : mark a (cut a c P x) := by
  have := s.line;have := s.bound
  rcases e with rfl|rfl
  · exact quitZero s (q.pin.mp p)
  exact .inr ⟨⟨q.pin.mpr p,by unfold D; omega⟩,.inl ⟨fun z => z.2 (.inl rfl),
    fun z => by have := q.shape a z.1;omega⟩⟩

end
end Interval.Strand
