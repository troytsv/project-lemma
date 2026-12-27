import StrandHinge

namespace Interval.Strand
noncomputable section
variable {a c x y i : Nat} {P : Board}

theorem Hinged.high (s : Size a c) (q : Hinged a c i P) (px : P x) (py : P y) (d : x≠y)
    (k : (2*a-c+3≤x ∧ x<2*a ∧ 2*a-c+3≤y ∧ y<2*a) ∨
         (x=2*a-c+2 ∧ y=2*a) ∨ (y=2*a-c+2 ∧ x=2*a)) :
    Hinged a c i (duo a c P x y) := by
  have := s.line;have := s.bound;have := q.tiny
  have h : ∀ z, z≤a → (duo a c P x y z ↔ P z) := by
    intro z p;rw [duo_eq];exact and_iff_left (by unfold Gone D;omega)
  obtain ⟨b,f,w,g⟩ := q.pins
  refine ⟨q.tiny,fun t => q.linkIndex t.1.1,fun _ t => q.shape _ t.1.1,⟨(h _ (by omega)).mpr b,(h _ (by omega)).mpr f,
    (h _ (by omega)).mpr w,(h _ (by omega)).mpr g⟩,?_,?_,?_,?_⟩
  · rw [duo_eq,duo_eq,q.link]
    apply and_congr_right;intro _;unfold Gone D;omega
  · exact .inl ((h _ (by omega)).mpr (q.top.resolve_right fun p => p _ (by omega) px))
  · rw [popEq (Q:=P) (by intro z _ r;exact h _ (by omega))]
    exact q.even
  rcases k with ⟨l,r,u,v⟩|p
  · have := dropTwo (a:=a) (c:=c) l r u v px py d (by omega)
    have := q.ceil;omega
  rw [popEq (Q:=P) (by intro z l r;rw [duo_eq];exact and_iff_left (by unfold Gone D;omega))]
  exact q.ceil

theorem Hinged.low (s : Size a c) (q : Hinged a c i P) (px : P x) (py : P y)
    (d : x≠y) (l : 3≤x) (r : x<c+1) (u : 3≤y) (v : y<c+1)
    (k : x=c ∨ y=c ∨ ∀ z, 2*a-c+2≤z → P z → False) :
    Hinged a c i (duo a c P x y) := by
  have := s.line;have := s.bound;have := q.tiny
  have h : ∀ z, z≤2 ∨ z=a-1 ∨ z=a → (duo a c P x y z ↔ P z) := by
    intro z p;rw [duo_eq];exact and_iff_left (by unfold Gone D;omega)
  have gone : ∀ z, 2*a-c+2≤z → ¬duo a c P x y z := by
    intro z t b
    obtain ⟨f,g⟩ := (duo_eq ..).mp b
    have := q.shape _ f;unfold Gone D at g
    rcases k with k|k|k
    · omega
    · omega
    exact k _ t f
  obtain ⟨b,f,w,g⟩ := q.pins
  refine ⟨q.tiny,fun t => q.linkIndex t.1.1,fun _ t => q.shape _ t.1.1,⟨(h _ (by omega)).mpr b,(h _ (by omega)).mpr f,
    (h _ (by omega)).mpr w,(h _ (by omega)).mpr g⟩,
    iff_of_false (gone _ (by omega)) (gone _ (by omega)),.inr gone,?_,?_⟩
  · have := dropTwo (a:=a) (c:=c) l r u v px py d (by omega)
    have := q.even;omega
  rw [pop0 (by intro z e _;exact gone _ (by omega))]

theorem Hinged.loss (s : Size a c) (v : Hinged a c i P) : Loss a c (mark a) P := by
  have := s.line;have := s.bound;have := v.tiny
  refine sustained P (Hinged a c i) _ (2*a+1) ?_ v
  intro Q q
  refine ⟨fun z t => by have := q.shape z t; omega,q.safe s,?_⟩
  intro x p
  by_cases pins : x=0 ∨ x=a-1 ∨ x=a
  · exact .inl (q.quit s pins)
  right
  by_cases two : x=i
  · subst x
    exact ⟨a,⟨q.pins.2.2.2,by unfold D;omega⟩,.inr ((q.toPlain s).loss s)⟩
  have vz:=q.shape x p
  by_cases lo : x≤c
  · have f : 3≤x := by omega
    obtain ⟨y,l,r,h,d,k⟩ := eraser (by omega) q.top p f (by omega) q.even
    exact ⟨y,⟨h,by unfold D; omega⟩,.inl (q.low s p h d f (by omega) l r k)⟩
  by_cases left : x=2*a-c+2
  · subst x;have h:=q.link.mp p
    exact ⟨_,⟨h,by unfold D;omega⟩,.inl (q.high s p h (by omega) (.inr (.inl ⟨rfl,rfl⟩)))⟩
  by_cases right : x=2*a
  · subst x;have h:=q.link.mpr p
    exact ⟨_,⟨h,by unfold D;omega⟩,.inl (q.high s p h (by omega) (.inr (.inr ⟨rfl,rfl⟩)))⟩
  have k : 2*a-c+3≤x := by omega
  have b : x<2*a := by omega
  obtain ⟨y,l,r,h,d⟩ := popOther k b p q.ceil
  exact ⟨y,⟨h,by unfold D; omega⟩,.inl (q.high s p h (Ne.symm d) (.inl ⟨k,b,l,r⟩))⟩

#print axioms Hinged.loss
end
end Interval.Strand
