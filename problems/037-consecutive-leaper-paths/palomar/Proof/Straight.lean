module

public import Proof.Routing

@[expose] public section
namespace Thin.Wide
namespace Straight

/-- Travel from the parity-p end of pair j to its other end.
    The extra mark, if present, is at 2j-2r-p or 2j+2r+2-p.
    The two labels in either detour differ by 1-2p. -/
inductive Wire (r l t p : Int) : Int → Int → Int → Prop where
  | up (j : Int) (lo : 0 ≤ j) (hi : j < 2*r+2)
      (left : ¬ (-l ≤ 2*j-2*r-p ∧ 2*j-2*r-p < 0))
      (right : ¬ (4*r+4 ≤ 2*j+2*r+2-p ∧ 2*j+2*r+2-p < 4*r+4+t))
      (small : 2*j < r) :
      Wire r l t p (2*j+p) (2*j+r+1) (2*j+1-p)
  | down (j : Int) (lo : 0 ≤ j) (hi : j < 2*r+2)
      (left : ¬ (-l ≤ 2*j-2*r-p ∧ 2*j-2*r-p < 0))
      (right : ¬ (4*r+4 ≤ 2*j+2*r+2-p ∧ 2*j+2*r+2-p < 4*r+4+t))
      (large : r ≤ 2*j) :
      Wire r l t p (2*j+p) (2*j-r) (2*j+1-p)
  | leftIn (j : Int) (lo : -l ≤ 2*j-2*r-p) (hi : 2*j-2*r-p < 0) :
      Wire r l t p (2*j+p) (2*j-r) (2*j-2*r-p)
  | leftOut (j : Int) (lo : -l ≤ 2*j-2*r-p) (hi : 2*j-2*r-p < 0) :
      Wire r l t p (2*j-2*r-p) (2*j-r+1-2*p) (2*j+1-p)
  | rightIn (j : Int) (lo : 4*r+4 ≤ 2*j+2*r+2-p) (hi : 2*j+2*r+2-p < 4*r+4+t) :
      Wire r l t p (2*j+p) (2*j+r+1) (2*j+2*r+2-p)
  | rightOut (j : Int) (lo : 4*r+4 ≤ 2*j+2*r+2-p) (hi : 2*j+2*r+2-p < 4*r+4+t) :
      Wire r l t p (2*j+2*r+2-p) (2*j+r+2-2*p) (2*j+1-p)

variable {r l t p : Int}

set_option maxHeartbeats 2000000 in
theorem separation (h : Size r l t) (hp : 0 ≤ p) (hp' : p < 2)
    {x y z a b c : Int} (e : Wire r l t p x y z) (f : Wire r l t p a b c) :
    (y=b → x=a ∧ z=c) ∧ (x=a → y=b) ∧ (z=c → y=b) ∧ (x=c → ¬ core r x) := by
  obtain ⟨s,d,d',u,u'⟩ := h
  unfold core
  cases e <;> cases f <;> omega

theorem slots (h : Size r l t) (hp : 0 ≤ p) (hp' : p < 2) :
    Slots r l t (Wire r l t p) (fun x => ¬ core r x) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y z e
    obtain ⟨s,d,d',u,u'⟩ := h
    unfold inside leg
    cases e <;> omega
  · intro x y z a b e f
    exact (separation h hp hp' e f).1 rfl
  intro x y z a b c e f
  exact (separation h hp hp' e f).2

theorem pair (r l t p j : Int) (lo : 0 ≤ j) (hi : j < 2*r+2) :
    (∃ y, Wire r l t p (2*j+p) y (2*j+1-p)) ∨
    (∃ x y z, Wire r l t p (2*j+p) y x ∧ Wire r l t p x z (2*j+1-p)) := by
  by_cases a : -l ≤ 2*j-2*r-p ∧ 2*j-2*r-p < 0
  · exact .inr ⟨_,_,_,.leftIn j a.1 a.2,.leftOut j a.1 a.2⟩
  by_cases b : 4*r+4 ≤ 2*j+2*r+2-p ∧ 2*j+2*r+2-p < 4*r+4+t
  · exact .inr ⟨_,_,_,.rightIn j b.1 b.2,.rightOut j b.1 b.2⟩
  by_cases k : 2*j < r
  · exact .inl ⟨_,.up j lo hi a b k⟩
  exact .inl ⟨_,.down j lo hi a b (by omega)⟩

theorem extra (h : Size r l t) (hp : 0 ≤ p) (hp' : p < 2)
    {x : Int} (i : inside r l t x) (o : ¬ core r x) (e : x%2=p) :
    ∃ a y z b, Wire r l t p a y x ∧ Wire r l t p x z b ∧ core r a := by
  obtain ⟨s,d,d',u,u'⟩ := h
  unfold inside at i
  unfold core at o ⊢
  by_cases neg : x < 0
  · let j := x/2+r+p
    have eq : x = 2*j-2*r-p := by dsimp only [j]; omega
    rw [eq]
    exact ⟨_,_,_,_,.leftIn j (by omega) (by omega),.leftOut j (by omega) (by omega),by omega⟩
  let j := x/2-r-1+p
  have eq : x = 2*j+2*r+2-p := by dsimp only [j]; omega
  rw [eq]
  exact ⟨_,_,_,_,.rightIn j (by omega) (by omega),.rightOut j (by omega) (by omega),by omega⟩

end Straight

theorem plain_exists {r l t p : Int} (h : Size r l t) (hp : 0≤p) (hp' : p<2) :
    ∃ R, Plain r l t p R := by
  have g := Straight.slots h hp hp'
  refine ⟨Straight.Wire r l t p,g.toSound,?_,?_,?_,?_,?_⟩
  · intro x hx
    apply g.port (fun o => o hx)
    unfold core at hx
    have c : x = 2*(x/2)+p ∨ x = 2*(x/2)+1-p := by
      rcases (show p=0 ∨ p=1 by omega) with rfl|rfl <;> omega
    rcases Straight.pair r l t p (x/2) (by omega) (by omega) with ⟨y,e⟩ | ⟨u,y,z,e,f⟩
    · exact ⟨y,_,_,e,c⟩
    rcases c with a|a
    · exact ⟨y,_,_,e,.inl a⟩
    exact ⟨z,_,_,f,.inr a⟩
  · intro x i o e
    obtain ⟨_,_,_,_,u,v,_⟩ := Straight.extra h hp hp' i o e
    exact g.joint ⟨_,_,v⟩ ⟨_,_,u⟩
  · intro x o e y k
    obtain ⟨a,b,w,d⟩ := k
    obtain ⟨s,lo,hi,lo',hi'⟩ := h
    unfold core at o
    rcases (show p=0 ∨ p=1 by omega) with rfl|rfl <;> cases w <;> omega
  · intro P a j lo hi
    have c : P (2*j+p) ↔ P (2*j+1-p) := by
      rcases Straight.pair r l t p j lo hi with ⟨_,e⟩ | ⟨_,_,_,e,f⟩
      · exact a e
      exact (a e).trans (a f)
    by_cases q : p = 0
    · rwa [show 2*j+p=2*j by omega,show 2*j+1-p=2*j+1 by omega] at c
    rw [show 2*j+p=2*j+1 by omega,show 2*j+1-p=2*j by omega] at c
    exact c.symm
  intro P a b f x i o e
  obtain ⟨_,_,_,_,u,_,c⟩ := Straight.extra h hp hp' i o e
  exact (a u).symm.trans (f _ c)

end Thin.Wide
