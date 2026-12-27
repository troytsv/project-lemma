import ZeroPassOddRun
namespace Screen.Coast.Narrow.AtEnd
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000


theorem north (sz : Bounds a c k n) (f : Room a c (3*a) P) (q0 : P (3*a))
    (p : First a j P) (u : j≤n) (r : y=k ∨ y=k-1)
    (miss : ¬∀ j, j<n → P (3*a+j))
    (e : (1+pop P (3*a+1) (3*a+y))%2=0) :
    Answer a c P (2*a+(k+n)) (2*a+y) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  have :=sz.odd;have :=sz.e
  obtain ⟨r₀,h⟩ : ∃ r, n+(1+2*r)=k := ⟨(k-n)/2,by omega⟩
  obtain ⟨m,b⟩ : ∃ m, 3+2*m+3=n := ⟨(n-6)/2,by omega⟩
  let R := duo a c P (2*a+(k+n)) (2*a+y)
  have cap (z) (p : R z) : z≤4*a := by
    apply Nat.le_of_not_gt;intro w
    have g:=p.1.2;have d:=p.2;unfold D at g d
    apply miss
    intro j j₀
    have u := (Gap.physicalD sz.toSize.region).mp (show D a c (3*a+j) z by unfold D;omega)
    have m : Physical.Board a c (3*a+j) := by
      refine ⟨by omega,?_⟩
      rw [←Physical.monoid sz.toSize.region.2.1,Interval.member sz.toSize.region]
      omega
    exact f.ok.2 z p.1.1 _ m u.1 u.2
  refine f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega) ?_
  refine (lowerBoard sz.toSize (CrestWord.certify h b)
    ((f.toReady.keep sz.toSize (by omega)).keep sz.toSize (by omega)) cap).mp (calculate.mpr ?_)
  have gd (j) (v : j<a) : R (2*a+j) ↔ j≠k+n ∧ j≠y := by
    unfold R duo cut D
    simp only [f.haveAt (2*a+j) (by omega) (by omega),true_and];omega
  have gq (j) (v : j<a) : R (3*a+j) ↔ P (3*a+j) ∧ j<y := by
    unfold R duo cut D
    constructor
    · rintro ⟨⟨v,b⟩,d⟩;exact ⟨v,by omega⟩
    rintro ⟨z,b⟩;exact ⟨⟨z,by omega⟩,by omega⟩
  have tp : tip a R=Profile.right := by
    simp only [tip,Profile.right,Tip.mk.injEq,onB,offB]
    rw [show 2*a=2*a+0 by omega,show 3*a=3*a+0 by omega]
    refine ⟨(gd _ (by omega)).mpr (by omega),(gq _ (by omega)).mpr ⟨q0,by omega⟩,?_⟩
    intro p;exact p.1.2 (by unfold D;omega)
  have eR : height a R k = pop P (3*a+1) (3*a+y) := by
    unfold height
    rw [Rim.popAdd _ (j:=3*a+y) (by omega) (by omega),pop0 (P:=R) (l:=3*a+y), Nat.add_zero]
    · apply popEq
      intro z l u
      obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤z)
      rw [gq _ (by omega),and_iff_left (by omega)]
    intro z l u
    obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤z)
    rw [gq _ (by omega)]
    exact fun h=>by have :=h.2;omega
  change inside (joint a k R) (tip a R) m (header m (joint a k R) (outside n (Profile.slot a R) r₀ 3))=1
  rw [tp]
  have ph : First a j R := by
    obtain ⟨l,o,p,q⟩:=p
    refine ⟨l,o,(gq _ (by omega)).mpr ⟨p,by omega⟩,?_⟩
    intro t f z b;exact q t f z b.1.1
  refine top m b ph u ?_ ?_ ?_
  · intro j h v
    have d :=(gd j (by omega)).mpr (by omega)
    have t : ¬R (3*a+k+j) := by
      rw [Nat.add_assoc,gq _ (by omega)]
      exact fun h=>by have :=h.2;omega
    have w : R (2*a+k+j) := by rw [Nat.add_assoc,gd _ (by omega)];omega
    unfold joint
    rw [onB.mpr d,offB.mpr t,onB.mpr w]
    cases ink R (3*a+j) <;> decide
  · have d :=(gd n (by omega)).mpr (by omega)
    have t : ¬R (3*a+k+n) := by
      rw [Nat.add_assoc,gq _ (by omega)]
      exact fun h=>by have :=h.2;omega
    have w : ¬R (2*a+k+n) := by rw [Nat.add_assoc,gd _ (by omega)];omega
    unfold joint
    rw [onB.mpr d,offB.mpr t,offB.mpr w]
    cases ink R (3*a+n) <;> decide
  refine westOpen r₀ h (by omega) ?_ (fun j l u=>(gd _ (by omega)).mpr (by omega)) (by rwa [eR])
  rcases r with r|r
  · apply Or.inl
    rw [slotDark,gq _ (by omega),gd _ (by omega),gd _ (by omega)]
    exact ⟨⟨fun x=>by have :=x.2;omega,by omega⟩,by omega⟩
  apply Or.inr
  rw [slotLit,slotDark,gq _ (by omega),gd _ (by omega),gq _ (by omega),gd _ (by omega)]
  exact ⟨⟨fun x=>by have :=x.2;omega,by omega⟩,fun x=>by have :=x.2;omega,by omega⟩

theorem low (sz : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : ¬P (3*a+1)) (qk : P (3*a+(k-1)))
    (p : First a j P) (u : j≤n) : ¬goodAt a c off P (3*a-1) := by
  have :=sz.l;have :=sz.w;have :=sz.sum;have :=sz.offset
  rw [show 3*a-1=2*a+(k+n) by omega]
  have b : ¬∀ z, z<n → P (3*a+z) := fun h=>q1 (h 1 (by omega))
  by_cases g : (1+pop P (3*a+1) (3*a+k))%2=0
  · exact (north sz f q0 p u (.inl rfl) b g).reject
  have d : pop P (3*a+1) (3*a+k)=pop P (3*a+1) (3*a+(k-1))+1 := by
    rw [show 3*a+k=3*a+(k-1)+1 by omega,grow _ (by omega),bit1 qk]
  exact (north sz f q0 p u (.inr rfl) b (by omega)).reject

#print axioms low
end
end Screen.Coast.Narrow.AtEnd
