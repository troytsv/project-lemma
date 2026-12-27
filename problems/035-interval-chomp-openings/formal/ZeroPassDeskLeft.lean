import ZeroPassDesk
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

/-- Remove the first point of the central interval, retaining the even left wing. -/
theorem byLeft (s : Bounds a c k m) (h : Desk a c 0 P)
    (l : 2≤i) (u : i<a) (w : i≤m ∨ k<i)
    (ev : pop P (4*a+3) (4*a+min i (m+1))%2=0) :
    ¬goodAt a c off P (3*a+i) := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset
  let R:=play2 a c i (m+1) P
  have t : Vect a c i (m+1) P R := vect s h (by omega) (by omega) (by omega) (by omega) (by omega)
  have a₁ (z) (p : R z) (g : 4*a<z) :
      4*a+3≤z ∧ z<4*a+min i (m+1) := by
    obtain ⟨q,r⟩:=(t.top z g).mp p
    have :=smallTop s h q g;unfold Gone D at r;omega
  apply deny (j:=m+1) s h (by omega) (by omega) (by omega) (by omega) (by omega)
  refine Narrow.xAny (P:=R) s t.room (t.zero (by omega) (by omega)) ((t.q 1 (by omega)).mpr (by omega))
    (fun z p=>by have :=a₁ _ p;omega) ?_ t.even (t.full s w (by omega))
  by_cases d : 3≤i
  · rw [Rim.popAdd _ (j:=4*a+3) (by omega) (by omega),
        pop0 (l:=4*a+2) (by intro z l u p;have :=a₁ _ p (by omega);omega),Nat.zero_add,
        Rim.popAdd _ (j:=4*a+min i (m+1)) (by omega) (by omega),
        pop0 (l:=4*a+min i (m+1)) (by intro z l _ p;have :=a₁ _ p (by omega);omega),Nat.add_zero]
    rw [popEq (Q:=P)]
    · exact ev
    intro z l u;rw [t.top z (by omega)];exact and_iff_left (by unfold Gone D;omega)
  rw [pop0 (by intro z l u p;have :=a₁ _ p (by omega);omega)]

/-- Against a move in the middle interval either order with Q₁ works. -/
theorem clearCenter (s : Bounds a c k m) (h : Desk a c 0 P) (l : m≤i) (u : i≤k+2) :
    Answer a c P (3*a+i) (3*a+1) := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset
  let R:=play2 a c i 1 P
  have t : Vect a c i 1 P R := vect s h (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨j,d,e,r⟩ : ∃ j,m<j ∧ j≤k ∧ j≠i := ⟨if i=k then k-1 else k,by split <;> omega⟩
  refine ⟨left s h (by omega),⟨left s h (by omega),by unfold D;omega⟩,Narrow.bareAny (P:=R) s
    t.room (t.zero (by omega) (by omega)) ?_ (.inr ?_) t.even ⟨j,d,e,(t.q _ (by omega)).mpr (by omega)⟩⟩
  · intro z p;apply Nat.le_of_not_gt; intro b
    obtain ⟨q,r⟩:=(t.top z b).mp p
    have :=h.stop _ q;unfold Gone D at r;omega
  rw [show 4*a=3*a+a by omega,Nat.add_assoc (3*a) k,t.q _ (by omega),t.q _ (by omega)];omega

#print axioms byLeft
#print axioms clearCenter

end
end Screen.DuoPass.FifthHigh.ZeroRead
