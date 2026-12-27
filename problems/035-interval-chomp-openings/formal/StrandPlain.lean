import StrandFan

namespace Interval.Strand
noncomputable section
variable {a c x y : Nat} {P : Board}

theorem Plain.step (s : Size a c) (q : Plain a c P) (px : P x) (py : P y)
    (d : x≠y) (case1 : (1≤x ∧ x≤c ∧ 1≤y ∧ y≤c ∧
        (x=c ∨ y=c ∨ ∀ z, 2*a-c+1≤z → P z → False)) ∨
      (2*a-c+1≤x ∧ x<2*a ∧ 2*a-c+1≤y ∧ y<2*a)) :
    Plain a c (duo a c P x y) := by
  have := s.line;have := s.bound
  have st : ∀ z, z=0 ∨ z=a-1 → (duo a c P x y z ↔ P z) := by
    intro z t
    rw [duo_eq];apply and_iff_left_of_imp
    intro _;unfold Gone D;omega
  have p := st 0 (.inl rfl)
  have t := st _ (.inr rfl)
  refine ⟨fun _ e => q.shape _ e.1.1,p.trans (q.pin.trans t.symm),
    fun v => ⟨fun h => (q.low (p.mp v)).1 h.1.1,fun h => (q.low (p.mp v)).2 h.1.1⟩,
    ?_,?_,?_⟩
  · rcases case1 with ⟨_,_,_,_,z⟩|r
    · right
      intro w l g
      have h := (duo_eq ..).mp g
      have := q.shape w h.1
      obtain ⟨u,v⟩ := h
      unfold Gone D at v
      rcases z with z|z|z
      · omega
      · omega
      exact z _ l u
    rcases q.top with k|k
    · exact .inl ⟨⟨k,by unfold D;omega⟩,by unfold D;omega⟩
    exact .inr fun _ l h => k _ l h.1.1
  · have := q.bottom
    rcases case1 with ⟨l,r,u,v,_⟩|h
    · have k := dropTwo (a:=a) (c:=c) l (show x<c+1 by omega) u (by omega) px py d (by omega)
      omega
    have v : pop (duo a c P x y) 1 (c+1)=pop P 1 (c+1) := by
      apply popEq;intro z l r;rw [duo_eq]
      exact and_iff_left (by unfold Gone D;omega)
    omega
  rcases case1 with ⟨_,_,_,_,z⟩|⟨l,r,u,v⟩
  · have k : pop (duo a c P x y) (2*a-c+1) (2*a)=0 := by
      apply pop0;intro w l r g
      obtain ⟨o,j⟩ := (duo_eq ..).mp g
      unfold Gone D at j
      rcases z with z|z|z
      · omega
      · omega
      exact z w l o
    omega
  have := q.ceil
  have k := dropTwo (a:=a) (c:=c) l r u v px py d (by omega)
  omega

theorem Plain.loss (s : Size a c) (v : Plain a c P) : Loss a c (mark a) P := by
  have := s.line;have := s.bound
  refine sustained P (Plain a c) _ (2*a) ?_ v
  intro Q q
  refine ⟨fun z t => by have := q.shape z t; omega,q.safe s,?_⟩
  intro x p
  by_cases pins : x=0 ∨ x=a-1
  · exact .inl (q.returnAt s p pins)
  right
  by_cases lo : x≤c
  · have f : 1≤x := by omega
    obtain ⟨y,l,r,h,d,k⟩ := eraser (by omega) q.top p f (by omega) q.bottom
    exact ⟨y,⟨h,by unfold D; omega⟩,.inl (q.step s p h d (.inl ⟨f,lo,l,by omega,k⟩))⟩
  have ht := q.shape x p
  have k : 2*a-c+1≤x := by omega
  have b : x<2*a := by omega
  obtain ⟨y,l,r,h,d⟩ := popOther k b p q.ceil
  exact ⟨y,⟨h,by unfold D; omega⟩,.inl (q.step s p h (Ne.symm d) (.inr ⟨k,b,l,r⟩))⟩

#print axioms Plain.loss
end
end Interval.Strand
