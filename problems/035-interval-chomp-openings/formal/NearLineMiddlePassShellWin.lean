import NearLineMiddlePassShellMove
namespace NearPass.Band
open Interval NearRim
noncomputable section
variable {a c x y i j l r z : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

theorem Shell.mirror (s : Size a c) (b : Shell a c y P) (p : P x) (l : a≤x) :
    mates a c x y P := by
  have := s.width;have := s.offset;have := s.even;have := b.even;have := b.bound
  have u := b.shape _ p
  have v : a+k a c<2*a := by unfold k;omega
  by_cases h : x<a+y
  · obtain ⟨i,d,t,z,f,g,r⟩ := b.left.mate p l h (by omega)
    exact ⟨_,_,f,g,by omega,by omega,by omega,r,b.lowPair s d t z f g⟩
  have e : x≠a+y := fun w=>b.absent (w ▸ p)
  by_cases j : x<a+(c-3)
  · obtain ⟨i,d,t,z,f,g,r⟩ := b.right.mate p (by omega) j (by omega)
    exact ⟨_,_,f,g,by omega,by omega,by omega,r,b.rightPair s d t z f g⟩
  by_cases m : x<a+k a c
  · obtain ⟨i,d,t,f,r⟩ := popOther (by omega) m p (b.balance s).2
    exact ⟨_,_,p,f,r.symm,by omega,by omega,.inl rfl,b.midPair s (by omega) m d t r.symm p f⟩
  by_cases n : x<2*a-1
  · obtain ⟨i,d,t,z,f,g,r⟩ := b.edge.mate p (by omega) n (by unfold k;omega)
    exact ⟨_,_,f,g,by omega,by omega,by omega,r,b.edgePair s d t z f g⟩
  have ex : x≠2*a-1 := fun w=>b.last (w ▸ p)
  obtain ⟨i,d,t,z,f,g,r⟩ := b.row.mate p (by omega) u (by omega)
  exact ⟨_,_,f,g,by omega,by omega,by omega,r,b.crestPair s d t z⟩

theorem shellLaw (s : Size a c) (hl : HighLaw a c) : ShellLaw a c := by
  intro y P b
  induction e : count P (2*a+y) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    rw [recursion]
    refine ⟨fun t=>t,?_⟩
    rintro ⟨x,p,t⟩
    by_cases l : x<a
    · exact b.free s hl x l ⟨p,t⟩
    obtain ⟨i,j,v,w,g,d,u,r,m⟩ := b.mirror s p (by omega)
    have f := dropSize a c v _ (b.shape _ v)
    have k := dropSize a c (survives (a:=a) (c:=c) w g.symm u) _ (b.shape _ w)
    obtain ⟨w₁,w₂⟩ := both v w g u d (ih _ (Nat.lt_trans k (e ▸ f)) m rfl)
    rcases r with rfl|rfl
    · exact (recursion.mp t).2 ⟨_,w₁⟩
    exact (recursion.mp t).2 ⟨_,w₂⟩

#print axioms shellLaw
end
end NearPass.Band
