import ZeroPassRoof
import ZeroPassRim
import ZeroPassWipe
import FinalShelf
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

structure Broken (a c k m j : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q0 : P (3*a)
  mid : ∀ i, m<i → i≤k → P (3*a+i)
  cap : ∀ x,P x → 4*a≤x → 4*a+k<x ∧ x<5*a
  even : pop (CrestPass.hole a P) 1 (a+1)%2=0
  high : pop P (4*a+k+1) (5*a)%2=0
  dark : ¬P (3*a+(k+m))
  head : Head a j P
  early : j<m
  lo : ∀ i,m-2≤i → i≤m → P (3*a+i)
  gap : ∃ i,1≤i ∧ i<m ∧ ¬P (3*a+(k+i))

theorem Broken.val (s : Bounds a c k m) (h : Broken a c k m j P) :
    weight a k P m%2=1 := by
  have :=s.w;have :=s.l;have :=s.sum;have :=s.offset
  have e:=h.even
  have w : CrestPass.hole a P a := by
    unfold CrestPass.hole;rw [show 3*a+a=4*a by omega];intro p;have :=h.cap _ p (by omega);omega
  rw [grow _ (by omega : 1≤a),bit1 w] at e
  have g := Rim.popAdd (CrestPass.hole a P) (by omega : 1≤m+1) (by omega : m+1≤k+m+1)
  rw [Rim.popAdd _ (j:=k+1) (by omega : m+1≤k+1) (by omega),
    pop0 (l:=m+1) (r:=k+1) (fun z l u t=>t (h.mid _ (by omega) (by omega))),Nat.zero_add] at g
  unfold weight
  rw [←g,show k+m+1=a by omega]
  omega

theorem Broken.edge (s : Bounds a c k m) (h : Broken a c k m j P)
    (last : ¬P (3*a+(k+(m-1)))) :
    Loss a c off (duo a c P (3*a-1) (3*a+(m+1))) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.early
  let R:=duo a c P (3*a-1) (3*a+(m+1))
  have q (z) (u : z<a) : R (3*a+z) ↔ P (3*a+z) ∧ z≠m+1 ∧ z≠k+m := by
    unfold R;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega
  have t (z) (u : z≤m) : R (3*a+z) ↔ P (3*a+z) := (q z (by omega)).trans (and_iff_left (by omega))
  have b : Head a j R := ⟨h.head.even,h.head.pos,(t _ (by omega)).mpr h.head.live,
    fun i l d p=>h.head.holes _ l d p.1.1⟩
  apply rim (P:=R) s ((h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega)) b
  · exact ⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩
  · intro z p; have :=h.cap z p.1.1;have :=p.2;unfold D at this;omega
  · intro z u
    unfold R;rw [duo_eq,and_iff_right (h.f.haveAt _ (by omega) (by omega))];unfold Gone D;omega
  · intro z l u;rw [q z (by omega),and_iff_right (h.mid z l u)];omega
  · exact fun z l u=>(t _ u).mpr (h.lo z l u)
  · exact fun p=>h.dark p.1.1
  · exact fun p=>last p.1.1
  have r : weight a k R m=weight a k P m := by
    unfold weight
    congr 1
    · exact popEq fun z _ d=>not_congr (t z (by omega))
    apply popEq
    intro z l u
    apply not_congr
    rw [q z (by omega)]
    refine and_iff_left_of_imp fun p=>⟨by omega,?_⟩
    intro e;subst z;exact h.dark p
  rw [r];exact h.val s

#print axioms Broken.edge

end
end Screen.DuoPass.FifthHigh.ZeroRead
