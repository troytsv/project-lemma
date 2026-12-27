import MiddlePassD
namespace MiddlePass.Band
open Interval Rim
noncomputable section
variable {a c x y i j l r z : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem Zone.cPair (s : Size a c) (f : Zone a c P) (pt : ProtectedTarget a c)
    (l : (c-2)+(c-1)≤j) (u : j≤a-3)
    (d : c-2≤x) (v : x<j) (e : j%2=1)
    (q : x≤j-(c-1) ∨ x+1=j) :
    pair a c P (a+j) (2*a+x) := by
  have := s.width;have := s.offset;have := s.even
  let R := cut a c P (a+j)
  let Q := duo a c P (a+j) (2*a+x)
  have m : c≤j := by omega
  have t : R (2*a+x) := (f.interval s m u (by omega)).mpr (.inl (by omega))
  have a₀ : Frame a c Q := duoFrame f.toFrame (by omega) (by omega)
  have b : inBand a j Q := f.hitB s (by omega) (by omega)
  have c₀ : ∀ i, i<c-2 → Q (2*a+i) := fun i r=>
    survives ((f.interval s m u (by omega)).mpr (.inl (by omega))) (by omega) (by omega)
  have g : ∀ z, Q z → z<2*a+j ∨ 3*a+(j-(c-1))≤z ∧ z<3*a+j := by
    intro z p
    by_cases i : z<2*a
    · exact .inl (by omega)
    exact (f.interval s m u (by omega)).mp p.1
  have h : MiddlePass.T a Q a%2=0 := by
    have v : MiddlePass.T a Q a+1=MiddlePass.T a R a := dPop (by omega) (by omega) (by omega) t
    have := show MiddlePass.T a R a=j from f.T s m u
    omega
  apply reverseB s (by omega) (by omega) (by omega)
    (f.C _ (by omega) (by omega)) t.1 t.2
  refine (pt a₀ l u b c₀ g).mpr ⟨h,?_⟩
  have z : ∀ z, 3*a≤z → z<3*a+j → (Q z ↔ 3*a+(j-(c-1))≤z ∧ z<3*a+x) := by
    intro z l r
    change cut a c (cut a c P (a+j)) (2*a+x) z ↔ _
    rw [cut,f.interval s m u (by omega)]
    unfold D;omega
  rcases q with q|q
  · rw [pop0 (by intro i k w p;have := (z _ k w).mp p;omega)]
  rw [Gap.add _ (j:=3*a+(j-(c-1))) (by omega) (by omega),
    Gap.add _ (l:=3*a+(j-(c-1))) (j:=3*a+x) (by omega) (by omega),
    pop0 (l:=3*a) (by intro i k w p;have := (z _ k (by omega)).mp p;omega),
    pop0 (l:=3*a+x) (by intro i k w p;have := (z _ (by omega) w).mp p;omega),
    popfull (l:=3*a+(j-(c-1))) (fun i k w=>(z _ (by omega) (by omega)).mpr ⟨k,w⟩)]
  omega

theorem Zone.cReply (s : Size a c) (f : Zone a c P) (pt : ProtectedTarget a c)
    (l : c-2≤x) (u : x<a-4) (d : x≤k a c-4 ∨ x%2=0) :
    ∃ j, pair a c P (a+j) (2*a+x) := by
  have := s.width;have := s.offset;have := s.odd;have := s.even
  unfold k at d
  by_cases h : x≤a+1-c-4
  · exact ⟨x+(c-1)+x%2,f.cPair s pt (by omega) (by omega) l (by omega) (by omega) (by omega)⟩
  exact ⟨x+1,f.cPair s pt (by omega) (by omega) l (by omega) (by omega) (by omega)⟩

theorem Zone.bOdd (s : Size a c) (f : Zone a c P) (hall : HallLaw a c)
    (l : c-1≤j) (u : j<(c-2)+(c-1)) (d : j%2=1) :
    goodAt a c off (cut a c P (a+j)) (2*a) := by
  have := s.width;have := s.offset;have := s.odd;have := s.even
  let Q := duo a c P (a+j) (2*a)
  have m : ∀ z, 2*a≤z → (Q z ↔ 2*a<z ∧ z<2*a+j) := by
    intro z r
    unfold Q duo
    rw [cut,f.slice s l (by omega) r]
    unfold D; omega
  have p : cut a c P (a+j) (2*a) := (f.slice s l (by omega) (by omega)).mpr (.inl (by omega))
  refine ⟨p,hall.near (P:=Q) (duoFrame f.toFrame (by omega) (by omega))
    (fun z p=>by unfold k;by_cases t : 2*a≤z;have := (m z t).mp p;omega;omega)
    ⟨⟨f.C _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩ (fun r=>r.2 (.inl rfl)) ?_ ?_⟩
  · have v : above a Q+1=2*a-a := by
      apply cutCount (x:=a+j) (by omega) (by omega)
      intro z i t
      unfold Q
      rw [duoBefore (by omega) (by omega),and_iff_right (f.C _ (by omega) (by omega))]
      omega
    omega
  unfold MiddlePass.T
  rw [Gap.add _ (j:=2*a+1) (by omega) (by omega),
    Gap.add _ (l:=2*a+1) (j:=2*a+j) (by omega) (by omega),
    pop0 (l:=2*a) (by intro z i t p;have := (m z i).mp p;omega),
    pop0 (l:=2*a+j) (by intro z i t p;have := (m z (by omega)).mp p;omega),
    popfull (l:=2*a+1) (fun z i t=>(m z (by omega)).mpr ⟨i,t⟩)]
  omega
#print axioms Zone.cReply
#print axioms Zone.bOdd

end
end MiddlePass.Band
