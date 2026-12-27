module

public import Proof.Seed
public import Proof.Turn

@[expose] public section

namespace Thin.Plus
open Site

variable {r a s x l : Nat} {A : Trace Site}

/-- Reversing the columns puts the contact on the left, and reverses
    the end bar. The auxiliary of the contact is not cut. -/
theorem facing (R : Ready r a r A) (bar : Wide r A (a*r) l x)
    (pos : s+x+2*r+2=4*r+2) (off : l≠1) :
    EndBand r (4*r+3) a s (2*r+2) := by
  obtain ⟨B,Q,m⟩ := turned R.strip
  obtain ⟨i,e⟩ := R.contact
  have u := m e
  have v := m bar.2.1
  have w := m bar.1
  simp only [turn,Nat.sub_self] at u v w
  rw [show 4*r+2-(3*r+2)=r by omega] at u
  rw [show 4*r+2-(x+(2*r+2))=s by omega] at v
  rw [show 4*r+2-x=s+(2*r+2) by omega] at w
  exact ⟨B,i,1,l,_,Q,u,⟨v,w,by intro j; have := (mark.inj j).2; omega⟩,.inl (Ne.symm off)⟩

/-- The extra column is occupied separately in each family.
    No finite example or periodicity assumption is used. -/
theorem single {r : Nat} (hr : 3≤r) :
    TwoLists r (4*r+3) ∧ ClosedSeed r (4*r+3) := by
  obtain ⟨A,P⟩ := ready (a:=0) hr (by decide) hr
  obtain ⟨B,Q⟩ := ready (a:=1) hr (by decide) hr
  apply end_seed (s:=2) (d:=2*r+2) hr
  · apply facing P (l:=0) (x:=2*r-2) _ (by omega) (by decide)
    rw [Nat.zero_mul]
    exact P.upper rfl
  apply facing Q (l:=r-1) (x:=r-3) _ (by omega) (by omega)
  rw [Nat.one_mul]
  exact Q.lower rfl _ (by omega) (by omega)

end Thin.Plus
