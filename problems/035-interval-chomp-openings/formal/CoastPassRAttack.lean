import CoastPassNRead
namespace Current.Wide.Arch.CoastPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n b x y i j r t : Nat} {P : Pos}
set_option maxHeartbeats 900000

variable (s : Size a c k n) (e : n%2=0) (l : 10≤n) (w : 3*n≤k+1)
    (f : Room a c (3*a) P) (lo : 3≤i) (hi : i<n) (oi : i%2=1)
    (flag : j=k ∨ j=n-1 ∧ i<j ∨ i=n-1 ∧ k≤j)
    (q : ∀ z, z<a → (P (3*a+z) ↔ z≠i ∧ z≠j ∧ (z≠k+n ∨ P (3*a+(k+n)))))
include s e l w f lo hi oi flag q


theorem attackNorth (u : i<t) (v : t≤n) (p : y=k ∨ y+1=k)
    (choice : y=k ↔ ((t=n ∧ j≠n-1) ∨ (t<n ∧ j=n-1))) :
    Answer a c P (2*a+(k+t)) (2*a+y) := by
  have :=s.sum;have :=s.offset;have :=s.odd
  obtain ⟨r,h⟩:∃ r, n+(1+2*r)=k := ⟨(k-n)/2,by omega⟩
  obtain ⟨m,b⟩:∃ m, 3+2*m+3=n := ⟨(n-6)/2,by omega⟩
  refine f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega) ?_
  refine (lowerBoard s (CrestWord.certify h b)
    ((f.toReady.keep s (by omega)).keep s (by omega)) ?_).mp (calculate.mpr ?_)
  · intro z h
    have d : ¬D a c (3*a+i) z := by
      intro r
      obtain ⟨l₁,l₂⟩:=(Gap.physicalD s.region).mp r
      have hz:=f.ok.2 z h.1.1 _ (fullAfter s.region (by omega : 2*a≤3*a) i) l₁ l₂
      exact ((q _ (by omega)).mp hz).1 rfl
    have := h.1.2; have := h.2
    unfold D at *;omega
  have cp : y=k ↔ (t=3+2*m+3 ∧ j≠3+2*m+2) ∨ (t<3+2*m+3 ∧ j=3+2*m+2) := by omega
  clear choice
  have jp : i<j := by omega
  have jg : j=3+2*m+2 ∨ 3+2*m+3<j := by omega
  have jh : j=n-1 ∨ k≤j := by omega
  clear flag
  let R := board a c P (k+t) y
  have gd := rowD f (k+t) y
  have gq (z) (h : z<a) := rowQ s (k+t) y z (by omega) (by omega) h q
  have tp : tip a R=right := by
    simp only [tip,right,Tip.mk.injEq,onB,offB]
    rw [show 2*a=2*a+0 by omega,show 3*a=3*a+0 by omega]
    refine ⟨(gd _ (by omega)).mpr (by omega),(gq _ (by omega)).mpr ?_,?_⟩
    · exact ⟨by omega,by omega,.inl (by omega),by omega,by omega⟩
    intro p;exact p.2 (by unfold D; omega)
  have dk : slot a R y=dark := by
    simp only [slot,R,dark,Slot.mk.injEq,offB]
    first | refine ⟨?_,?_,?_,?_⟩ | refine ⟨?_,?_⟩
    all_goals first | rw [gd _ (by omega)]; omega | rw [gq _ (by omega)]
    all_goals first | exact ⟨by omega,by omega,.inl (by omega),by omega,by omega⟩ | intro h; obtain ⟨_,_,_,_,_⟩:=h;omega
  have z : ∀ d, n<d → d<y → slot a R d=both := by
    intro d d₁ d₂
    simp only [slot,R,both,Slot.mk.injEq,onB]
    first | refine ⟨?_,?_,?_,?_⟩ | refine ⟨?_,?_⟩
    all_goals first | rw [gd _ (by omega)]; omega | rw [gq _ (by omega)]
    all_goals first | exact ⟨by omega,by omega,.inl (by omega),by omega,by omega⟩ | intro h; obtain ⟨_,_,_,_,_⟩:=h;omega
  have top : y<k → slot a R k=lit := by
    intro h'
    simp only [slot,R,lit,Slot.mk.injEq,onB,offB]
    first | refine ⟨?_,?_,?_,?_⟩ | refine ⟨?_,?_⟩
    all_goals first | rw [gd _ (by omega)]; omega | rw [gq _ (by omega)]
    all_goals first | exact ⟨by omega,by omega,.inl (by omega),by omega,by omega⟩ | intro h; obtain ⟨_,_,_,_,_⟩:=h;omega
  change inside (joint a k R) (tip a R) m (header m (joint a k R) (outside n (slot a R) r 3))=1
  rw [tp,northEntry r h w l p z dk top]
  exact nRead lo oi u (by omega) jp jg
    (fun z l u=>marks s w f hi q (by omega) v p z l (by omega)) cp

#print axioms attackNorth
end
end Current.Wide.Arch.CoastPass
