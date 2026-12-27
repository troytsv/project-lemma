import TiltLastMark
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Tilt
open UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000



structure Shed (a c k m : Nat) (P : Board) : Prop extends Deck a c k m P where
  low : lo a P m%2=0
  high : hi a k P m%2=1
  mid : ∀ i, m<i → i≤k → P (3*a+i)

theorem Shed.mark (s : Bounds a c k m) (u : Shed a c k m P)
    (l : 2≤i) (r : i<m-2) : Clear a c k P (2*a+(k+i)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R := duo a c P (2*a+(k+i)) (2*a+k)
  have eq (z) (b : z<4*a) : R z ↔ P z ∧ z≠2*a+(k+i) ∧ z≠2*a+k ∧ z<3*a+k := by
    unfold R;rw [duo_eq];apply and_congr_right;intro;unfold Gone D;omega
  have d (z) (h : z≤k+m) : R (2*a+z) ↔ z<k+(m-1) ∧ z≠k+i ∧ z≠k := by
    rw [eq _ (by omega),u.d _ (by omega)];omega
  have q (z) (h : z≤k+m) : R (3*a+z) ↔ P (3*a+z) ∧ z<k := by
    rw [eq _ (by omega)];apply and_congr_right;intro;omega
  have f : Ready a c R := (u.f.keep s.toSize (by omega : 2*a≤2*a+(k+i))).keep s.toSize (by omega)
  have cap : ∀ z, R z → z<4*a := fun _ p => u.cap _ p.1.1
  have tip' : Profile.tip a R=Profile.right := by
    simp only [Profile.tip,Profile.right,Tip.mk.injEq,onB,offB]
    refine ⟨?_,(eq _ (by omega)).mpr ⟨u.q,by omega,by omega,by omega⟩,by intro h;have :=cap _ h;omega⟩
    rw [←Nat.add_zero (2*a),d _ (by omega)];omega
  have edge : Edge a k m R Profile.dark Profile.both Profile.both := by
    intro j b h
    by_cases w : j=k
    · rw [ite_eq_left w,slotDark,q _ (by omega),d _ (by omega)];omega
    rw [ite_eq_right w,ite_self,slotBoth,q _ (by omega),d _ (by omega)]
    exact ⟨⟨u.mid _ b h,by omega⟩,by omega⟩
  have hold (j) (h : j≤m-2) (v : 1≤j) : R (2*a+k+j) ↔ j≠i := by
    rw [Nat.add_assoc,d _ (by omega)];omega
  have base (j) (b : 1≤j) (h : j≤m) :
      joint a k R j=⟨ink R (3*a+j),true,false,ink R (2*a+k+j)⟩ := by
    rw [joint,onB.mpr ((d _ (by omega)).mpr (by omega))]
    have dark : ¬R (3*a+k+j) := by rw [Nat.add_assoc,q _ (by omega)];omega
    rw [offB.mpr dark]
  have capPair (j) (b : m-1≤j) (h : j≤m) : joint a k R j=lost true := by
    rw [base _ (by omega) h,onB.mpr ((q _ (by omega)).mpr ⟨u.tail _ (by omega) h,by omega⟩)]
    have dark : ¬R (2*a+k+j) := by rw [Nat.add_assoc,d _ (by omega)];omega
    rw [offB.mpr dark];rfl
  have pen : joint a k R (m-2)=crown true := by
    rw [base _ (by omega) (by omega),onB.mpr ((q _ (by omega)).mpr ⟨u.tail _ (by omega) (by omega),by omega⟩),
      onB.mpr ((hold _ (by omega) (by omega)).mpr (by omega))];rfl
  have p : lo a R (m-3)=lo a P m := by
    unfold lo
    rw [Rim.popAdd (CrestPass.hole a P) (j:=m-3+1) (by omega) (by omega),
      pop0 (l:=m-3+1) (fun z b h t=>t (u.tail _ (by omega) (by omega))),Nat.add_zero]
    apply holeEq;intro z b h;rw [q _ (by omega)];apply and_iff_left;omega
  have val : Loss a c off R := by
    obtain ⟨n,r'⟩ : ∃ n, 3+2*n+3=m := ⟨(m-6)/2,by omega⟩
    apply (transfer s f cap tip' edge (s':=9) (d:=13) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) r').mpr
    rw [header,capPair _ (by omega) (by omega),capPair _ (by omega) (by omega),
      show 3+2*n+1=m-2 by omega,pen]
    refine markRead n (i:=i) ?_ ?_ (fun _ d h=>hold _ (by omega) d) ?_ l
    · rw [show 3+2*n=m-3 by omega,p,u.low,gapU,ite_eq_left (by omega)]
      decide +kernel
    · intro z b h;rw [base _ b (by omega)]
      cases ink R (3*a+z) <;> cases ink R (2*a+k+z) <;> decide
    rw [base _ (by omega) (by omega),onB.mpr ((hold _ (by omega) (by omega)).mpr (by omega)),
      offB.mpr (fun h=>u.one h.1.1)];rfl
  exact ⟨2*a+k,⟨(u.d _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    fun _ _ _ => .inr (by unfold D;omega),val⟩
#print axioms Shed.mark

end Tilt
end
end Screen.DuoPass.FifthHigh

