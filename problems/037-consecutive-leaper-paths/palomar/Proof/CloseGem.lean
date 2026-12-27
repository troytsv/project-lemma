module

public import Proof.Twine
public import Proof.Residual

@[expose] public section
namespace Thin.Gem
open ThinWrap

variable {r : Int}

def oval (r : Int) (S : Wing) : Prop :=
  ∃ s t, Arc r (matrix r) S s t ∧ link r t s

theorem odd_board (hr : 3≤r) (ho : r%2=1) :
    Arc r (matrix r) (panels r) (.base (r,r)) (.base (0,r)) ∧
    oval r (panels r) := by
  constructor
  · apply (Twine.traverse hr ho (round_one r (by omega) ho)).change _ _ rfl rfl
    · exact fun _ => Iff.rfl
    intro a p
    simp only [extend,sector,panels]
    exact ⟨fun u => u.elim (fun l => ⟨.inl l.1,l.2⟩) (fun l => ⟨.inr l.1,l.2⟩),
      fun u => u.1.imp (fun e => ⟨e,u.2⟩) (fun e => ⟨e,u.2⟩)⟩
  obtain ⟨U,W,A,B,cov,sep⟩ := round_two r (by omega) ho
  have J := Twine.traverse hr ho A
  have u : exitAt r 0 (2*r,2*r-1) (0,r) := by
    refine ⟨.inr (.inl rfl),?_⟩
    rw [leave,ite_eq_left (by omega)]
    apply Prod.ext <;> simp only [sigma] <;> omega
  have v : exitAt r 0 (2*r-1,0) (r,r) := by
    refine ⟨.inr (.inr (.inl rfl)),?_⟩
    rw [leave,ite_eq_right (by omega)]
    apply Prod.ext <;> simp only [sigma] <;> omega
  have Z := J.glue (portArc r 0 B) u (fun _ _ g => g) (by
    intro a p g h
    rcases g with g|g
    · exact sep p g.2 h.2
    exact (by have := g.1;have := h.1;omega))
  refine ⟨.base (r,r),.port 0 (2*r-1,0),Z.change (fun _ => by simp [either,blanks]) ?_ rfl rfl,v⟩
  intro a p
  by_cases j : a=0
  · subst a; simp [extend,sector,panels,cov p]
  simp [extend,sector,panels,j]

/-- Closing the even board uses all but one port in panel zero. -/
theorem residual_ring (hr : 3≤r) (he : r%2=0)
    (J : Arc r (matrix r) (exceptBand r) (.base (r,0)) (.base (0,r))) :
    oval r (punched r) := by
  have u : exitAt r 0 (1,0) (0,r) := by
    refine ⟨.inr (.inr (.inl rfl)),?_⟩
    rw [leave,ite_eq_right (by decide)]
    apply Prod.ext <;> simp only [sigma] <;> omega
  have v : exitAt r 0 (2*r-1,2*r) (r,0) := by
    refine ⟨.inr (.inr (.inr rfl)),?_⟩
    rw [leave,ite_eq_right (by omega)]
    apply Prod.ext <;> simp only [sigma] <;> omega
  have Z := J.glue (portArc r 0 (band_open hr)) u (fun _ _ g => g) (by
    intro a p g h;exact g.2 ⟨h.1,h.2.1⟩)
  refine ⟨.base (r,0),.port 0 (2*r-1,2*r),Z.change
    (fun _ => by simp [either,blanks]) ?_ rfl rfl,v⟩
  intro a p
  by_cases j : a=0
  · subst a
    simp only [extend,sector,exceptBand,panels,punched,true_or,true_and,band,Ne,Prod.ext_iff,site]
    omega
  simp [extend,sector,exceptBand,panels,punched,j]

end Thin.Gem
