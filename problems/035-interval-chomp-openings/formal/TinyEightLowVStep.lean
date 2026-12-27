import TinyEightLowVRead
namespace Interval.Eight.Rock.V
open Cube
noncomputable section
variable {a g t u n v i j k m x y z r e f b d p h l : Nat} {P Q : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 120000


theorem digitsZero (e:∀ j,j<k → ¬Q (x+j)) : Jet.digits Q x k=0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Jet.digits,ih (fun j l=>e j (by omega)),bit0 (e k (by omega)),Nat.zero_mul,Nat.zero_add]

theorem strip (l:i≤b) (r:∀ j,j<k→(Q (x+j) ↔ P (x+j) ∧ i≤j ∧ j<b)) :
    Jet.digits Q x k=Jet.digits P x k%2^b-Jet.digits P x k%2^i := by
  let A:Board:=fun y=>P y ∧ y<x+b
  let B:Board:=fun y=>P y ∧ y<x+i
  have ab:Jet.digits Q x k+Jet.digits B x k=Jet.digits A x k:=by
    induction k with
    | zero => rfl
    | succ k ih =>
      have q:=ih (fun j h=>r j (by omega))
      rw [Jet.digits,Jet.digits,Jet.digits]
      by_cases e:k<i
      · rw [bit0 (show ¬Q (x+k) by rw [r k (by omega)];omega),
          Jet.equalEntry (show B (x+k) ↔ A (x+k) by unfold B A;apply and_congr_right;intro _;omega),Nat.zero_mul]
        omega
      rw [bit0 (show ¬B (x+k) by unfold B;omega),
        Jet.equalEntry (show Q (x+k) ↔ A (x+k) by rw [r k (by omega)];unfold A;apply and_congr_right;intro _;omega),Nat.zero_mul]
      omega
  rw [Jet.digMask (P:=P) (i:=b) (by intro j h;unfold A;apply and_congr_right;intro _;omega : ∀ j,j<k → (A (x+j) ↔ P (x+j) ∧ j<b)),
    Jet.digMask (P:=P) (i:=i) (by intro j h;unfold B;apply and_congr_right;intro _;omega : ∀ j,j<k → (B (x+j) ↔ P (x+j) ∧ j<i))] at ab
  omega

theorem upperDigits (r:∀ j,j<k→(Q (x+j) ↔ P (x+j) ∧ i≤j)) :
    Jet.digits Q x k=Jet.digits P x k-Jet.digits P x k%2^i := by
  rw [strip (P:=P) (i:=i) (b:=k+i) (by omega) (by intro j h;rw [r j h,and_iff_left (by omega : j<k+i)]),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Jet.width ..) (Nat.pow_le_pow_right (by decide) (by omega)))]

namespace Sheet
variable (s:Sheet a P t h u n v)
include s
theorem descend {b c d e f:Nat}
    (tt:b=Jet.digits (cut a 8 P x) 0 12)
    (hh:c=Jet.digits (cut a 8 P x) (a-7) 7)
    (uu:d=Jet.digits (cut a 8 P x) a 6)
    (nn:e=Jet.digits (cut a 8 P x) (2*a-7) 7)
    (vv:f=Jet.digits (cut a 8 P x) (2*a) 5) :
    Sheet a (cut a 8 P x) b c d e f := by
  obtain ⟨i,l,q⟩:=s.hole
  exact ⟨s.front.cutAt (Nat.zero_le _),fun z p=>s.cap z p.1,⟨i,l,fun w=>q w.1⟩,tt,hh,uu,nn,vv⟩

variable (lo:31≤a) (live:0<v)
include lo live
theorem takeT (l:j<12) (p:P j) :
    Sheet a (cut a 8 P j) (t-2^j) 127 (u%2^j) (n-n%2^j) (v%2^j-v%2^(j-7)) := by
  apply s.descend
  · rw [s.et]
    exact (Jet.digDrop l (by rwa [Nat.zero_add]) (by intro k b;unfold cut D;apply and_congr_right;intro _;omega)).symm
  · rw [←s.allHigh lo live,s.eh]
    exact (Jet.digEq (by intro k b;unfold cut D;apply and_iff_left;omega)).symm
  · rw [s.eu]
    exact (Jet.digMask (by intro k b;unfold cut D;apply and_congr_right;intro _;omega)).symm
  · rw [s.en]
    exact (upperDigits (by intro k b;unfold cut D;apply and_congr_right;intro _;omega)).symm
  rw [s.ev]
  exact (strip (by omega) (by intro k b;unfold cut D;apply and_congr_right;intro _;omega)).symm

theorem takeCenter (left:12≤x) (right:x<a-7) :
    Sheet a (cut a 8 P x) t 127 u 0 0 := by
  apply s.descend
  · rw [s.et]
    exact (Jet.digEq (by intro k b;unfold cut D;apply and_iff_left;omega)).symm
  · rw [←s.allHigh lo live,s.eh]
    exact (Jet.digEq (by intro k b;unfold cut D;apply and_iff_left;omega)).symm
  · rw [s.eu]
    exact (Jet.digEq (by intro k b;unfold cut D;apply and_iff_left;omega)).symm
  · exact (digitsZero (by intro k b;unfold cut D;intro e;exact e.2 (by omega))).symm
  exact (digitsZero (by intro k b;unfold cut D;intro e;exact e.2 (by omega))).symm

theorem takeH (l:j<7) :
    Sheet a (cut a 8 P (a-7+j)) t (127-2^j) u (n%2^j) 0 := by
  apply s.descend
  · rw [s.et]
    exact (Jet.digEq (by intro k b;unfold cut D;apply and_iff_left;omega)).symm
  · rw [←s.allHigh lo live,s.eh]
    exact (Jet.digDrop l (s.full lo live (by omega) (by omega)) (by intro k b;unfold cut D;apply and_congr_right;intro _;omega)).symm
  · rw [s.eu]
    exact (Jet.digEq (by intro k b;unfold cut D;apply and_iff_left;omega)).symm
  · rw [s.en]
    exact (Jet.digMask (by intro k b;unfold cut D;apply and_congr_right;intro _;omega)).symm
  exact (digitsZero (by intro k b;unfold cut D;intro e;exact e.2 (by omega))).symm

theorem takeU (l:j<6) (p:P (a+j)) :
    Sheet a (cut a 8 P (a+j)) t 127 (u-2^j) n (v%2^j) := by
  apply s.descend
  · rw [s.et]
    exact (Jet.digEq (by intro k b;unfold cut D;apply and_iff_left;omega)).symm
  · rw [←s.allHigh lo live,s.eh]
    exact (Jet.digEq (by intro k b;unfold cut D;apply and_iff_left;omega)).symm
  · rw [s.eu]
    exact (Jet.digDrop l p (by intro k b;unfold cut D;apply and_congr_right;intro _;omega)).symm
  · rw [s.en]
    exact (Jet.digEq (by intro k b;unfold cut D;apply and_iff_left;omega)).symm
  rw [s.ev]
  exact (Jet.digMask (by intro k b;unfold cut D;apply and_congr_right;intro _;omega)).symm

theorem takeN (l:j<7) (p:P (2*a-7+j)) :
    Sheet a (cut a 8 P (2*a-7+j)) t 127 u (n-2^j) v := by
  apply s.descend
  · rw [s.et]
    exact (Jet.digEq (by intro k b;unfold cut D;apply and_iff_left;omega)).symm
  · rw [←s.allHigh lo live,s.eh]
    exact (Jet.digEq (by intro k b;unfold cut D;apply and_iff_left;omega)).symm
  · rw [s.eu]
    exact (Jet.digEq (by intro k b;unfold cut D;apply and_iff_left;omega)).symm
  · rw [s.en]
    exact (Jet.digDrop l p (by intro k b;unfold cut D;apply and_congr_right;intro _;omega)).symm
  · rw [s.ev]
    exact (Jet.digEq (by intro k b;unfold cut D;apply and_iff_left;omega)).symm

theorem takeV (l:j<5) (p:P (2*a+j)) :
    Sheet a (cut a 8 P (2*a+j)) t 127 u n (v-2^j) := by
  apply s.descend
  · rw [s.et]
    exact (Jet.digEq (by intro k b;unfold cut D;apply and_iff_left;omega)).symm
  · rw [←s.allHigh lo live,s.eh]
    exact (Jet.digEq (by intro k b;unfold cut D;apply and_iff_left;omega)).symm
  · rw [s.eu]
    exact (Jet.digEq (by intro k b;unfold cut D;apply and_iff_left;omega)).symm
  · rw [s.en]
    exact (Jet.digEq (by intro k b;unfold cut D;apply and_iff_left;omega)).symm
  · rw [s.ev]
    exact (Jet.digDrop l p (by intro k b;unfold cut D;apply and_congr_right;intro _;omega)).symm

end Sheet
#print axioms Sheet.takeT

end
end Interval.Eight.Rock.V

