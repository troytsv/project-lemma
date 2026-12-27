import EightQuietLastStart
import EightQuietLastAux
namespace Interval.Eight.Last
noncomputable section
open Quiet Cube
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
variable {a m n i j b d h l t w x y z r K W g u v : Nat} {P Q:Board} {B:Data} {J:Mark}
theorem edgeSetup (lo:31≤a) (o:a%2=1) (f:Front a 8 allPts 0 P)
    (u:∀ x,x<2*a-7→P x) :
    Seen a (cut a 8 P (a-1)) (init (left a P) (right a P)) := by
  have l:left a P<64:=Jet.width _ _ _
  have b:right a P<128:=Jet.width _ _ _
  refine ⟨f.cutAt (Nat.zero_le _),?_,?_,?_,?_⟩
  · intro i h;rw [cut,and_iff_right (u i (by omega))];unfold D;omega
  · intro j h
    have eq:init (left a P) (right a P)=2^12*right a P+(2^6*left a P+63):=by unfold init;omega
    rw [eq,Nat.testBit_two_pow_mul_add (i:=12) _ (by omega),Nat.testBit_two_pow_mul_add (i:=6) _ (by decide)]
    have t : Nat.testBit 63 j=decide (j<6) :=Nat.testBit_two_pow_sub_one 6 _
    rw [t,cut]
    by_cases e:j<6
    · simp only [ite_eq_left (show j<12 by omega),ite_eq_left e,decide_eq_true e,seat,true_iff]
      exact ⟨u _ (by omega),by unfold D;omega⟩
    rw [ite_eq_right e]
    by_cases k:j<12
    · rw [ite_eq_left k,seat,ite_eq_right e,ite_eq_left k,left,Jet.digBit _ _ (by omega),
          show 2*a-7+(j-6)=2*a-13+j by omega,and_iff_left (by unfold D;omega)]
    rw [ite_eq_right k,seat,ite_eq_right e,ite_eq_right k,right,Jet.digBit _ _ (by omega),
        show 3*a-8+(j-12)=3*a-20+j by omega,and_iff_left (by unfold D;omega)]
  · have q:init (left a P) (right a P)<2^19:=by unfold init;omega
    rw [Nat.testBit_lt_two_pow q,popfull (by
      intro i r h;exact ⟨u i (by omega),by unfold D;omega⟩)]
    simp;omega
  rintro z ⟨_,x⟩;unfold D at x;omega


theorem edgePermit (lo:31≤a) (hg:g=3∨g=4)
    (dy:y=a-4 ∧ g=3 ∨ y=a-6)
    (full:∀ z,z<2*a-(2*g-3)→(P z↔z≠a+y))
    (mid:∀ i,7≤i → i<y-1 → P (2*a+i))
    (endpt:y<a-(2*g-3)-1 → P (2*a+(y-1)))
    (gone:∀ i,y≤i → i<a → ¬P (2*a+i)) :
    wideOk g (left a P) (right a P) := by
  have leftBit : ∀ k,k≤6 → y-(a-7)<k → 2*a-7+k≤2*a-(2*g-3) →
        left a P%2^k=2^k-1-2^(y-(a-7)) := by
    intro k l h t
    have z:(2^k-1:Nat).testBit (y-(a-7)):=by rw [Nat.testBit_two_pow_sub_one];simp [h]
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,erase z,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    apply and_congr_right;intro p
    rw [left,Jet.digBit _ _ (by omega),full _ (by omega)];omega
  have small:right a P<2^(y-(a-8)):=by
    apply Nat.lt_pow_two_of_testBit
    intro i d
    by_cases h:i<7
    · apply Bool.eq_false_iff.mpr;rw [Ne,right,Jet.digBit _ _ h,show 3*a-8+i=2*a+(a-8+i) by omega]
      exact gone _ (by omega) (by omega)
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Jet.width P (3*a-8) 7)
        (Nat.pow_le_pow_right (by decide) (by omega)))
  have rightBit:∀ k,k≤7→a-8+k≤y→(k=y-(a-8)→y<a-(2*g-3)-1) →
      right a P%2^k=2^k-1:=by
    intro k l t h;apply enough l
    intro j r;rw [show 3*a-8+j=2*a+(a-8+j) by omega]
    by_cases c:a-8+j=y-1
    · rw [c];exact endpt (h (by omega))
    exact mid _ (by omega) (by omega)
  rcases hg with rfl|rfl
  · have k:=leftBit 4 (by decide) (by omega) (by omega)
    left;refine ⟨rfl,?_⟩
    rcases dy with ⟨t,_⟩|t
    · have f:=rightBit 3 (by decide) (by omega) (by omega)
      rw [show y-(a-7)=3 by omega] at k
      rw [show y-(a-8)=4 by omega] at small
      left;omega
    have f:=rightBit 2 (by decide) (by omega) (by omega)
    rw [show y-(a-7)=1 by omega] at k
    rw [show y-(a-8)=2 by omega] at small
    right;omega
  have k:=leftBit 2 (by decide) (by omega) (by omega)
  have f:=rightBit 1 (by decide) (by omega) (by omega)
  rw [show y-(a-7)=1 by omega] at k
  rw [show y-(a-8)=2 by omega] at small
  right;omega

end
end Interval.Eight.Last
