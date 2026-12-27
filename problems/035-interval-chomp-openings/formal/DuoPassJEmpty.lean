import DuoPassOpenUpper
namespace Screen.DuoPass.Opening
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

theorem replies (s : Bounds a c k m) (il : 4≤i) (iu : i≤m-2) (ev : i%2=0)
    (g : Reflect a c m) (x : Nat) (b : bandMove a m x) (p : ground a c i x)
    (q : x>4*a ∨ x≤3*a+i ∨ (x-3*a)%2=0) :
    Loss a c off (duo a c (ground a c i) x (emptyMove a m i x)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e
  have :=p.1;have :=p.2.2;unfold bandMove at b
  unfold emptyMove
  rw [ite_eq_right (by omega)]
  by_cases h : x=4*a+1
  · rw [ite_eq_left h,h,swapped]
    exact high s il iu g (by omega) (by omega) (by omega)
  rw [ite_eq_right h]
  by_cases d : x=4*a+2
  · rw [ite_eq_left d,d];exact middle s il iu
  rw [ite_eq_right d]
  by_cases a' : 4*a<x
  · rw [ite_eq_left a'];exact high s il iu g (by omega) (by omega) (by omega)
  rw [ite_eq_right a']
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  rw [Nat.add_sub_cancel_left]
  by_cases e : j%2=0
  · rw [ite_eq_left e];exact double s il iu (by omega) (by omega) e
  rw [ite_eq_right e,ite_eq_left (by omega),Nat.add_assoc]
  exact simple s il iu (by omega) (by omega) (by omega) (by omega) (.inl (by omega)) (.inr (by omega))
#print axioms replies

theorem empty (s : Params a c r m) (large : 10≤m) (wide : 3*m≤r) (v : Screen.slot m i) (h : 4≤i) (g : Reflect a c m) :
    Loss a c off (board a c i i 1 i nil nil) := by
  have := s.cm; have := s.length; have := s.away; have := s.em
  have q := v
  unfold Screen.slot at q
  have sz:=bounds s large wide
  have gap {b} (j) (ij:i<j) (u:j<m) (o:j%2=1) :=
    Y.Jump.finalGap s large wide v h ij u o (flexReplies sz h q.2.2 ij u o) (b:=b)

  change Loss a c off (loose a c i)
  apply recursion.mpr
  refine ⟨fun z => z,?_⟩
  rintro ⟨x,p,w⟩
  by_cases d : x≤3*a ∨ 3*a+m<x ∧ x<4*a-m
  · exact lowAttack s large (looseHold s v h) d ⟨p,w⟩
  by_cases u : 4*a-m≤x ∧ x≤4*a
  · have z : cut a c (loose a c i) x=cut a c (ground a c i) x := by
      funext y; apply propext
      constructor
      · rintro ⟨t,k⟩
        rcases looseRange t with t|t
        · exact ⟨t,k⟩
        unfold D at k; omega
      rintro ⟨t,k⟩
      exact ⟨.inl ⟨t.1,t.2.1,t.2.2,t.2.2⟩,k⟩
    exact exits s large wide h q.2.1 _ u.1 u.2 (z ▸ w)
  have b : bandMove a m x := by unfold bandMove; omega
  rcases looseRange p with t|t
  · by_cases k : x>4*a ∨ x≤3*a+i ∨ (x-3*a)%2=0
    · have z := looseEq s v h b t k
      exact reject w z (replies sz h q.2.1 q.2.2 g _ b t k)
    have y : cut a c (loose a c i) x (5*a+1) :=
      ⟨.inr (.inl (by omega)),by unfold D; unfold bandMove at b; omega⟩
    unfold bandMove at b
    let j:=x-3*a
    have z := gap (b:=1) j (by unfold j;omega) (by unfold j;omega) (by unfold j;omega) (by omega) (by omega)
    rw [show 3*a+j=x by unfold j; omega] at z
    exact (recursion.mp w).2 ⟨_,y,z⟩
  have y : cut a c (loose a c i) x (3*a+(i+1)) :=
    ⟨.inl ⟨by omega,fullAfter (complete s) (by omega) _,by omega,by omega⟩,by unfold D; omega⟩
  have z := gap (b:=x-5*a) (i+1) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show 5*a+(x-5*a)=x by omega,Layers.swap] at z
  exact (recursion.mp w).2 ⟨_,y,z⟩

#print axioms empty

end
end Screen.DuoPass.Opening



