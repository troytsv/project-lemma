import NearLineMiddlePassAfterB
namespace NearPass.Band
open Interval NearRim
noncomputable section
variable {a c x i j l r : Nat} {y : Bool} {P Q : Board}
set_option maxHeartbeats 1300000


theorem rest (s : Size a c) (com : Common a c) (ch : Critical a c) (packet : PacketLaw a c)
    (f : After a c y P) (l : a≤x) (r : x<4*a-3) (u : x≠move a (!y)) (v : x≠z a)
    (w : x≠lastC a) (e : ¬oddRange a c y x) : ¬goodAt a c off P x := by
  have := s.width; have := s.offset; have := s.odd; have := s.even
  have eq : k a c=a+1-c := rfl
  have g := afterZone s f
  have no : x≠move a y → x≠3*a ∧ x≠3*a-2 := by
    cases y <;> simp [move] at u ⊢ <;> omega
  by_cases t : x=move a y
  · exact fun h => f.clip _ h.1 (.inl t.symm)
  obtain ⟨t₁,t₂⟩ := no t
  by_cases bb : x<2*a
  · rw [show x=a+(x-a) by omega]; exact bAfter s com ch packet f (by omega)
  by_cases dd : 3*a<x
  · by_cases d : x=3*a+(c-2)
    · rw [d]; exact refute (pointPair s ch f).2
    rw [show x=3*a+(x-3*a) by omega]
    obtain ⟨_,p⟩ := g.dReply s com.mid com.pt (x:=x-3*a) (by omega) (by omega) (by omega)
    exact refute p.2
  by_cases q : x=3*a-4
  · rw [q];exact refute (pointPair s ch f).1
  unfold z at v; unfold lastC at w
  rw [show x=2*a+(x-2*a) by omega]
  by_cases lo : x-2*a<c-2
  · by_cases cp : x-2*a≠1 ∨ P (3*a)
    · exact refute (com.lo g lo cp)
    cases y
    · rw [show x-2*a=1 by omega]
      exact refute (oPair s ch f (.inl rfl)).1
    exact False.elim (cp (.inr (afterRange s f (by omega) (by omega) (show 3*a≠3*a-2 by omega))))
  by_cases ce : x-2*a≤k a c-4 ∨ (x-2*a)%2=0
  · obtain ⟨_,p⟩ := g.cReply s com.pt (by omega) (by omega) ce
    exact refute p.2
  have t : x<3*a-4 := by omega
  clear w q v t₁ t₂ no dd r l
  cases y
  · simp [oddRange,lastOdd] at e
    by_cases sh : x-2*a=k a c-3
    · rw [sh];exact ch.rebound _ f
    exact refute (oPair (i:=x-2*a) s ch f (by omega)).2
  simp [oddRange,lastOdd] at e
  exact refute (lPair (i:=x-2*a) s ch f (by omega)).2

theorem holePair (s : Size a c) (ch : Critical a c) (f : After a c y P)
    (u : oddRange a c y x) (l : low a c y≤i) (r : i<x+2*a) :
    pair a c P x i := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have p : 2*a+(a+1-c)≤x ∧ x≤3*a-6 := by unfold oddRange lastOdd at u;omega
  have t : move a y=3*a-2 ∨ move a y=3*a := by unfold move;split <;> omega
  have q := f.full _ l (by omega)
  have e : ¬D a c x i := by unfold low at l;unfold D;omega
  have w := ch.corner y P f x u i l r
  have eq : duo a c P x i=duo a c P i x := by
    funext z;apply propext;rw [duoEq,duoEq];exact and_congr_right (fun _=>and_comm)
  refine ⟨⟨⟨q,e⟩,w⟩,survives (afterRange s f (by omega) (by omega) (by omega))
      (by unfold low at l;omega) (by unfold low at l;omega),?_⟩
  rw [eq] at w; exact w

theorem prefixLaw (s : Size a c) (com : Common a c) (ch : Critical a c) (packet : PacketLaw a c) :
    Prefix a c where
  raw _ h g _ := simpleRaw s com ch h g
  rest _ _ f _ := rest s com ch packet f
  near := ch.near
  cap := ch.cap
  corner y P f x u := by
    have := s.offset;have := s.width;have := s.odd;have := s.even
    have d : low a c y<x+2*a ∧ x≤3*a-6 ∧ (x+2*a-low a c y)%2=1 := by
      unfold low move;cases y <;> simp [oddRange,lastOdd] at u ⊢ <;> omega
    have v : pop P (low a c y) (x+2*a)=x+2*a-low a c y := popfull
      (fun _ l r=>f.full _ l (by omega))
    exact ⟨fun q=>False.elim (refute (holePair s ch f u (Nat.le_refl _) d.1).1 q),by omega⟩
  puncture y P f i l r _ := by
    have := s.offset;have := s.width;have := s.odd
    have v : oddRange a c y (lastOdd a) := by
      unfold oddRange lastOdd;split <;> omega
    exact (holePair s ch f v l (by unfold lastOdd;omega)).2

#print axioms prefixLaw

end
end NearPass.Band
