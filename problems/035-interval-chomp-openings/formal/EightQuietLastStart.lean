import EightQuietLastPlay
namespace Interval.Eight.Last
noncomputable section
open Quiet Cube
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
variable {a m n i j b d h l t w x y z r K W g u v : Nat} {P Q:Board} {B:Data} {J:Mark}

theorem enough (l:i≤n) (q:∀ j,j<i → P (x+j)) :
    Jet.digits P x n%2^i=2^i-1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact ⟨And.left,fun h=>⟨h,(Jet.digBit _ _ (Nat.lt_of_lt_of_le h l)).mpr (q _ h)⟩⟩

def left (a:Nat) (P:Board) := Jet.digits P (2*a-7) 6
def right (a:Nat) (P:Board) := Jet.digits P (3*a-8) 7

theorem permit (lo:31≤a) (hg:g=3 ∨ g=4) (f:Front a 8 allPts 0 P)
    (u:∀ x,x<2*a-g→P x) (v:∀ i,7≤i→i<a-(2*g-3)→P (2*a+i)) :
    allowed g (left a P) (right a P) := by
  unfold allowed left right
  constructor
  · split
    · constructor
      · exact enough (i:=4) (by decide) (fun j h=>u _ (by omega))
      exact enough (i:=5) (by decide) (fun j h=>by
        rw [show 3*a-8+j=2*a+(a-8+j) by omega];exact v _ (by omega) (by omega))
    constructor
    · exact enough (i:=3) (by decide) (fun j h=>u _ (by omega))
    exact enough (i:=3) (by decide) (fun j h=>by
      rw [show 3*a-8+j=2*a+(a-8+j) by omega];exact v _ (by omega) (by omega))
  intro i h
  have l:=i.isLt
  have p:=(Jet.digBit _ _ l).mp h
  exact enough (by omega) (fun j r=>f.2.2 _ p _ trivial (by unfold D;omega))

theorem setup (lo:31≤a) (o:a%2=1) (hg:g=3 ∨ g=4) (f:Front a 8 allPts 0 P)
    (u:∀ x,x<2*a-g→P x) :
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

#print axioms setup
end
end Interval.Eight.Last

