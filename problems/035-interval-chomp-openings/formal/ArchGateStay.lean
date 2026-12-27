import ArchGateSelect
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Gate
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
variable {d L e z p : Nat}
theorem stable (s : Size a c k n) (h : Frame a c k n P) (b : key a k P) :
    ¬even a k P ∧ ¬moveTo a c k P (key a k) := by
  obtain ⟨z,u⟩:=b
  refine ⟨?_,?_⟩
  · unfold even;rcases u with p|p <;>omega
  rintro ⟨x,l,p,_,m⟩
  rcases highCases s h.toRail l p with ⟨d,g⟩|⟨i,i₁,i₂,rfl⟩
  · obtain ⟨a₁,_,_,y⟩:=takeV s d g p
    by_cases e:x=hi a
    · subst x
      have q:=topV (k:=k) s p
      rw [a₁,q] at m
      rcases u with t|t
      · exact t.1 p
      rcases m with r|r
      · omega
      exact r.1.2 rfl
    rw [ite_eq_right e] at y
    rw [a₁] at m
    rcases u with ⟨t,v₁,_⟩ | ⟨t,_,i,f,d₁⟩
    · rcases m with r|r
      · omega
      exact t r.1.1
    rcases m with ⟨k,_,_⟩|⟨_,w₁,j,f₁,d₂⟩
    · exact k ⟨t,e⟩
    by_cases j₁:i<x
    · have :=f₁.unique (f.remains s j₁ g p);omega
    have :=f.clear s d (by omega) p;omega
  have e:i≠hi a:=fun t=>z (t ▸ p)
  obtain ⟨m₁,_,v₁,w₁⟩:=takeW s i₁ i₂ p
  rw [ite_eq_right e] at w₁
  rw [m₁] at m
  rcases u with t|t <;>rcases m with t₁|t₁
  · omega
  · exact t.1 t₁.1
  · exact t₁.1 t.1
  omega

theorem missing (s : Size a c k n) (h : Ready a c P) (b : ¬key a k P)
    (e : ¬even a k P) (t : ¬P (hi a)) : moveTo a c k P (key a k) := by
  have f:w a k P%2=1:=by
    apply Classical.byContradiction;intro d
    unfold even at e
    exact b ⟨fun p=>t (prior s h p (by have :=s.sum;have :=s.offset;have :=s.big;unfold lo hi;omega)
      (Nat.le_refl _) (Nat.le_refl _)),.inl ⟨t,by omega,by omega⟩⟩
  obtain ⟨i,g⟩:=pickW f
  have :=g.low;have :=g.high
  by_cases j:v a k P%2=1
  · obtain ⟨q,d,y,r⟩:=takeW s g.low (by omega) g.on
    rw [ite_eq_right (Nat.ne_of_lt g.high)] at r
    exact ⟨i+a,by omega,g.on,fun p=>t (prior s h (d.mp p).1 (by omega) (Nat.le_refl _)
      (Nat.le_refl _)),.inl ⟨fun p=>t (q.mp p),by omega,by omega⟩⟩
  have p:=prior s h g.on g.low (Nat.le_refl _) (by omega)
  obtain ⟨q,d,_,r⟩:=takeV s g.low (by omega) p
  rw [ite_eq_right (Nat.ne_of_lt g.high)] at r
  have :=g.clear s g.low (Nat.le_refl _) p
  exact ⟨i,g.low,p,d,.inl ⟨fun p=>t (q.mp p).1,by omega,by omega⟩⟩
#print axioms stable
#print axioms missing
end Gate
end
end Current.Wide.Arch

