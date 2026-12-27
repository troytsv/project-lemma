import ArchGateLine
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Gate
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
variable {d L e z p : Nat}
theorem takeV (s : Size a c k n) (l : lo a k≤x) (u : x≤hi a) (b : P x) :
    (cut a c P x (hi a) ↔ P (hi a) ∧ x≠hi a) ∧
    ¬cut a c P x (hi a+a) ∧
    (∀ i, lo a k≤i → i≤hi a → (cut a c P x (i+a) ↔ P (i+a) ∧ i<x)) ∧
    v a k (cut a c P x)+(if x=hi a then 0 else 1)=v a k P := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  refine ⟨?_,?_,?_,?_⟩
  · unfold lo hi at *;unfold cut D;apply and_congr_right;intro;omega
  · intro z;have :=z.2;unfold D hi at this;unfold lo hi at *;omega
  · intro i d g;unfold cut D;apply and_congr_right;intro;unfold lo hi at *;omega
  unfold v
  split
  · rw [Nat.add_zero];exact popEq (P:=cut a c P x) (fun i d g=>and_iff_left (by unfold D;omega))
  apply popDrop l (by omega) b
  intro i d g;unfold cut D;apply and_congr_right;intro;unfold lo hi at *;omega

theorem takeW (s : Size a c k n) (l : lo a k≤x) (u : x≤hi a) (b : P (x+a)) :
    (cut a c P (x+a) (hi a) ↔ P (hi a)) ∧
    (cut a c P (x+a) (hi a+a) ↔ P (hi a+a) ∧ x≠hi a) ∧
    v a k (cut a c P (x+a))=v a k P ∧
    w a k (cut a c P (x+a))+(if x=hi a then 0 else 1)=w a k P := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  refine ⟨?_,?_,?_,?_⟩
  · exact and_iff_left (by unfold D;unfold lo hi at *;omega)
  · unfold cut D;apply and_congr_right;intro;unfold lo hi at *;omega
  · exact popEq (P:=cut a c P (x+a)) (fun i d g=>and_iff_left (by unfold D;unfold lo hi at *;omega))
  unfold w
  split
  · rw [Nat.add_zero];exact popEq (P:=cut a c P (x+a)) (fun i d g=>and_iff_left (by unfold D;omega))
  apply popDrop (by omega) (by omega) b
  intro i d g;unfold cut D;apply and_congr_right;intro;unfold lo hi at *;omega

theorem First.remains (s : Size a c k n) (t : First a k P i)
    (p : i<x) (u : x≤hi a) (b : P x) : First a k (cut a c P x) i := by
  have :=t.low
  obtain ⟨_,_,e,_⟩:=takeV s (by omega : lo a k≤x) u b
  exact ⟨t.low,t.high,(e _ t.low (by omega)).mpr ⟨t.on,p⟩,
    fun y l d g=>t.left y l d g.1⟩

theorem First.clear (s : Size a c k n) (t : First a k P i) (l : lo a k≤x)
    (e : x≤i) (b : P x) : w a k (cut a c P x)=0 := by
  have :=t.high
  obtain ⟨_,_,y,_⟩:=takeV s l (by omega) b
  apply pop0
  intro j d g q
  have z:= (y (j-a) (by omega) (by omega)).mp (by rw [Nat.sub_add_cancel (by omega)];exact q)
  exact t.left _ (by omega) (by omega) z.1

theorem First.afterTop (_s : Size a c k n) (t : First a k P i) :
    First a k (cut a c P (hi a+a)) i := by
  have :=t.high
  exact ⟨t.low,t.high,⟨t.on,by unfold D;omega⟩,fun y l d g=>t.left y l d g.1⟩
#print axioms takeV
#print axioms takeW
end Gate
end
end Current.Wide.Arch

