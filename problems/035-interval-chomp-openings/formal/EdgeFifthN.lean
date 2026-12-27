import EdgeFifthEntry
namespace Current.Wide.Arch.EdgeFifth
open Interval Watch Profile CrestRead CoastPass
noncomputable section
variable {a c k n i j r m x y t : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable (s : Size a c k n) (e : n%2=0) (l : 10≤n) (w : 3*n≤k+1)
    (f : Room a c (3*a) P) (lo : 2≤i) (hi : i≤n)
    (flag : j=n+2 ∨ j=k ∨ a≤j)
    (q : ∀ z, z<a → (P (3*a+z) ↔ z≠i ∧ z≠j ∧ (z≠k+n ∨ P (3*a+(k+n)))))
include s e l w f lo hi flag q

theorem northReply (u : i<t) (v : t≤n) (p : y=k ∨ y+1=k)
    (choice : y=k ↔ (j=n+2 ∧ t<n ∨ j≠n+2 ∧ t=n)) :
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
  let R := board a c P (k+t) y
  have gd : ∀ z, z<a → (R (2*a+z) ↔ z≠k+t ∧ z≠y) := rowD f (k+t) y
  have gq (z) (h : z<a) : R (3*a+z) ↔ z<y ∧ z≠i ∧ z≠j := by
    rw [show R=board a c P (k+t) y from rfl,rowQ s _ _ _ (by omega) (by omega) h q]
    constructor
    · rintro ⟨_,_,_,_,_⟩;omega
    intro g;exact ⟨by omega,by omega,.inl (by omega),by omega,by omega⟩
  have tp : tip a R=right := by
    simp only [tip,right,Tip.mk.injEq,onB,offB]
    rw [show 2*a=2*a+0 by omega,show 3*a=3*a+0 by omega]
    refine ⟨(gd _ (by omega)).mpr (by omega),(gq _ (by omega)).mpr (by omega),?_⟩
    intro p;exact p.2 (by unfold D;omega)
  have slots : outside n (slot a R) r 3 = if t=n then 13 else 11 := by
    refine outsideRead r h w l p ?_ ?_ ?_ (by omega) ?_ choice v
    all_goals
      intros
      simp only [slot,dark,lit,both,Slot.mk.injEq,onB,offB]
      rw [gq _ (by omega),gd _ (by omega)]
      omega
  change inside (joint a k R) (tip a R) m (header m (joint a k R) (outside n (slot a R) r 3))=1
  rw [tp,slots,←b]
  refine northRead m lo u (by omega) ?_
  intro z l₁ l₂
  rw [show R=board a c P (k+t) y from rfl,marks s w f (by omega) q u v p z l₁ (by omega)]
  simp [show z≠j by omega]
#print axioms northReply
end
end Current.Wide.Arch.EdgeFifth
