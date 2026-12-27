import EightQuietWords
namespace Interval.Eight.Quiet
noncomputable section
open Cube
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000
variable {a j t x y z i n b r d m w : Nat} {P Q : Board} {J : Mark}

theorem lower (lo:31≤a) (_t:y=2 ∨ y=3) (row:∀ z,z<a → (P z ↔ z≠j)) (i:x<a) :
    cut a 8 P y x ↔ x≠j ∧ x≠y := by
  rw [cut,row x i];unfold D;omega

theorem setup (lo:31≤a) (l:14≤j) (u:j≤a-3) (t:y=2 ∨ y=3)
    (row:∀ z,z<a → (P z ↔ z≠j)) (cap:∀ z,P z→z<a+j) (gone:¬P a)
    (e:d=min 5 (a-3-j)) (p q b c : Bool)
    (hp:p ↔ cut a 8 P y (a+1)) (hq:q ↔ cut a 8 P y (a+2))
    (hb:b ↔ cut a 8 P y (2*a-5)) (hc:c ↔ cut a 8 P y (2*a-4)) :
    Decode a (cut a 8 P y) (start y d p q b c) := by
  have h0:=startBits t (show d<6 by omega) p q b c
  refine ⟨⟨h0.1,?_⟩,?_,hb,hc⟩
  · intro i r
    rw [h0.2 i r];unfold cell
    by_cases f:i<13
    · split
      · rw [lower lo t row (by omega)];omega
      rw [lower lo t row (by omega)];omega
    rw [hp,hq,ite_eq_right (by omega)]
    by_cases x:i=14
    · rw [show a-13+i=a+1 by omega];simp [x]
    by_cases z:i=15
    · rw [show a-13+i=a+2 by omega];simp [z]
    simp only [f,x,z,false_and,false_or,false_iff]
    rintro ⟨p,q⟩
    have : a-13+i=a := by unfold D at q;omega
    exact gone (this ▸ p)
  rintro z ⟨p,h⟩
  have := cap z p;unfold D at h;omega

theorem parity (lo:31≤a) (o:a%2=1) (l:14≤j) (_u:j≤a-3) (t:y=2 ∨ y=3)
    (row:∀ z,z<a → (P z ↔ z≠j)) (e:d=min 5 (a-3-j)) :
    4≤pop (cut a 8 P y) 6 (a-16) ∧ pop (cut a 8 P y) 6 (a-7)%2=(if d=5 then 1 else 0) := by
  constructor
  · apply Nat.le_trans _ (monoPop _ (show 10≤a-16 by omega))
    rw [popfull (by intro z r b;rw [lower lo t row (by omega)];omega)]
    decide
  split
  · have f:=popDrop (P:=fun _=>True) (Q:=cut a 8 P y) (show 6≤j by omega)
       (show j<a-7 by omega) trivial (by intro z r b;rw [lower lo t row (by omega),true_and];omega)
    rw [popfull (fun _ _ _=>trivial)] at f
    omega
  rw [popfull (by intro z r b;rw [lower lo t row (by omega)];omega)]
  omega

end
end Interval.Eight.Quiet

