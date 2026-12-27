import EightJetEndRegular
namespace Interval.Eight.Jet.End
open Current
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
variable {a x y z v i j k n m u r t d w : Nat} {P Q : Board} {K : Nat → Nat}

variable {f:Bool}

theorem Base.jRow (b:Base a P f) (l:12≤j) (h:j≤a-12) : stop a P (j-1) := by
  have lo:=b.lo;have o:=b.odd
  by_cases t:f=false ∨ j≤a-14
  · have s:Start a j 0 f:=⟨l,h,.inl ⟨rfl,t⟩⟩
    by_cases d:j%2=0
    · exact (b.upper (i:=j-1) s (by omega) (by omega) (by simp;omega) (by decide)).1
    exact (b.lower (i:=j-1) s (by omega) (by omega) (by simp;omega) (by omega)).1
  have p:f=true:=by cases f <;>simp_all
  by_cases e:j=a-13
  · have s:Start a j 1 f:=⟨l,h,.inr ⟨p,by omega,by omega⟩⟩
    exact (b.lower (i:=j-3) s (by omega) (by omega) (by simp;omega) (by omega)).1
  have s:Start a j 2 f:=⟨l,h,.inr ⟨p,by omega,by omega⟩⟩
  exact (b.upper (i:=j-3) s (by omega) (by omega) (by simp;omega) (by decide)).1

theorem Base.kSmall (b:Base a P f) (l:6≤i) (h:i≤11) : stop a P (a-1+i) := by
  have lo:=b.lo;have o:=b.odd
  by_cases t:f=false ∨ 19≤a-14
  · have s:Start a 19 0 f:=⟨by decide,by omega,.inl ⟨rfl,t⟩⟩
    exact (b.lower s (by omega) (by omega) (by decide) (by omega)).2
  have p:f=true:=by cases f <;>simp_all
  have s:Start a 18 1 f:=⟨by decide,by omega,.inr ⟨p,by omega,by omega⟩⟩
  exact (b.lower s (by omega) (by omega) (by decide) (by omega)).2

theorem Base.lTop (b:Base a P f) (l:6≤i) (h:i≤a-14) (p:P (2*a-1+i)) : stop a P (2*a-1+i) := by
  have lo:=b.lo;have o:=b.odd
  by_cases t:f=true ∧ a-15≤i
  · have r:=b.roof t.1 _ p
    have s:Start a (a-12) 2 f:=⟨by omega,by omega,.inr ⟨t.1,by omega,by omega⟩⟩
    exact (b.upper s (by omega) (by omega) (by simp;omega) (by decide)).2
  let k:=max 12 (2*(i/2)+2)
  have s:Start a k 0 f:=by
    unfold k Start
    cases f <;>simp at * <;>omega
  exact (b.upper s (by unfold k;omega) (by unfold k;omega) (by unfold k;simp;omega) (by decide)).2

end
end Interval.Eight.Jet.End
