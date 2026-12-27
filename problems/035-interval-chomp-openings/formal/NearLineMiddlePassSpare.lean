import NearLineMiddlePassTower
namespace NearPass
open Interval NearRim
noncomputable section
variable {a c x : Nat} {P : Board}

theorem takeOne (s : Size a c) (v : P a)
    (k : P (2*a-1)) (p : P 1) (h : ground a P%2≠bit P (2*a)) :
    Exit a c P := by
  have := s.width;have := s.offset
  have h₀ : cut a c P 1 a := survives v (by omega) (by omega)
  have f : lowB a c (cut a c P 1)=1 := by
    apply popSingle (by omega) (by omega) h₀
    intro z i j t;have := t.2;unfold D at this;omega
  have e : cut a c P 1 (2*a) ↔ P (2*a) := and_iff_left (by unfold D;omega)
  have q : bit (cut a c P 1) (2*a)=bit P (2*a) := by unfold bit;rw [propext e]
  have j : lowC a c (cut a c P 1)=bit P (2*a) := by
    rcases digit P (2*a) with t|t
    · rw [t.1]
      apply popSingle (by omega) (by omega) (e.mpr t.2)
      intro z i j r; have := r.2;unfold D at this;omega
    rw [t.1]; apply pop0
    intro z i j r; have := r.2; unfold D at this
    exact t.2 ((show z=2*a by omega) ▸ r.1)
  have := ground_one (show 1<a by omega) p c
  refine ⟨1,p,.inr ⟨⟨k,by unfold D;omega⟩,h₀,by rw [f],?_,?_⟩⟩ <;>
    rcases digit P (2*a) with t|t <;> have := t.1 <;> omega

theorem useSpare (s : Size a c) (b : Tower a c P) (v : P a)
    (k : P (2*a-1)) (h : ground a P%2=1) (u : lowB a c P%2=1)
    (t : ¬P (2*a)) : Exit a c P := by
  have := s.width; have := s.offset
  by_cases j : P 1
  · exact takeOne s v k j (by rw [bit0 t];omega)
  have eq : tip a c (c-2) = 2*a-1 := by unfold tip NearPass.k;omega
  have star : Star a c (c-2) P := by
    refine ⟨b.field,by omega,?_,eq.symm ▸ k⟩
    intro z p
    rcases b.span _ p with g|g|g
    · exact .inl g
    · exact .inr (g.trans eq.symm)
    have l : z≠2*a := fun e=>t (e ▸ p)
    exact False.elim (j (b.field.2.2 _ p _ (.inl (by omega)) (by unfold D;omega)))
  obtain ⟨x,p,w,g,r,q⟩ := truncate s star h u v
  have f := w.far;rw [eq] at f
  have l : lowC a c (cut a c P x)=0 := by
    apply pop0
    intro z i j k
    have := w.within _ k;omega
  have h₀ : ¬cut a c P x (2*a) := fun u=>t u.1
  exact ⟨x,p,.inr ⟨f,q,r,by rw [g,bit0 h₀],by rw [l,bit0 h₀]⟩⟩

theorem removeTop (s : Size a c) (k : P (2*a-1))
    (h : ground a P%2=0) (e : lowB a c P%2=0) (f : lowC a c P%2=0) : Exit a c P := by
  have := s.width; have := s.offset
  have v : lowB a c (cut a c P (2*a-1))=lowB a c P := cPop (by omega) (by omega)
  have u : lowC a c (cut a c P (2*a-1))=lowC a c P := cPop (by omega) (by omega)
  exact ⟨_,k,.inl ⟨fun p=>p.2 (.inl rfl),by rw [ground_zero (by omega)];exact h,
    by rw [v,e],by rw [u,f]⟩⟩

theorem trimHigh (s : Size a c) (b : Tower a c P) (k : P (2*a-1))
    (h : ground a P%2=1) (e : lowB a c P%2=0) : Exit a c P := by
  have := s.width;have := s.offset
  have p : P (a+1-c) := b.field.2.2 _ k _ (.inr (by omega)) (by unfold D;omega)
  have u : lowB a c (cut a c P (a+1-c))=lowB a c P := cPop (by omega) (by omega)
  have := ground_one (by omega : a+1-c<a) p c
  refine ⟨_,p,.inl ⟨fun q=>q.2 (by unfold D;omega),by omega,by rw [u,e],?_⟩⟩
  unfold lowC; rw [pop0 (by intro z i j t;apply t.2;unfold D;omega)]

end
end NearPass
