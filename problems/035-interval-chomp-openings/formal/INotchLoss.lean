import INotchPay
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem notchCounters (g : Zone a c r d m s) (t : Nat) :
    Counters a c off (Notch a c r d s t) (price a r s t) (funds a t) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  refine ⟨fun _ _ v=>v,?_,?_⟩
  · intro P b x w
    have h := b.free g (Nat.le_of_not_lt fun e=>b.quiet g ⟨x,e,w⟩) w
    refine ⟨b.step g h,?_⟩
    rcases h with l|l
    · have := b.less g l w.1; omega
    have := (b.lessD g l w.1).1; omega
  intro P b h
  by_cases q : price a r s t P%2=1
  · obtain ⟨x,p,u,w⟩ := b.pay g q
    have := b.less g u p
    exact ⟨_,p,b.step g (.inl u),by omega,by omega⟩
  obtain ⟨x,l,u,p⟩ := popPoint (show funds a t P≠0 by omega)
  have := b.lessD g ⟨l,u⟩ p
  exact ⟨_,p,b.step g (.inr ⟨l,u⟩),by omega,by omega⟩

theorem Notch.loss (g : Zone a c r d m s) (b : Notch a c r d s t P) :
    lose a c P ↔ price a r s t P%2=0 ∧ funds a t P%2=0 := by
  exact (notchCounters g t).loss b ⟨3*a+t,fun z p=>by
    have := b.short
    have := g.len; have := g.band; have := g.big
    by_cases k : 2*a≤z
    · have := b.roof z k p; omega
    omega⟩

#print axioms Notch.loss
end
end Isle
