import EightHeadPortRoot
namespace Interval.Eight.Port
open Cube
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
variable {a i j k m n p q r t x y z u v : Nat} {P Q:Board}


def Pair (i j:Nat) :=
  i=1 ∧ 26≤j ∧ j≤32 ∨ i=2 ∧ (9≤j ∧ j≤15 ∨ j=40) ∨
  i=3 ∧ j=17 ∨ i=6 ∧ j=16 ∨ (i=4∨i=5∨i=8) ∧ j=15

theorem pairs (b:n<128) (p:Pair i j) :
    Known (strike (strike (initialWord n) i) j) := by
  obtain ⟨e1_26,e1_27,e1_28,e1_29,e1_30,e1_31,e1_32,e2_15,e3_17,e4_15,e5_15,e6_16,e8_15,e2_9,e2_10,e2_11,e2_12,e2_13,e2_14,e2_40⟩:=strikes ⟨n,b⟩
  rcases p with ⟨rfl,l,u⟩|⟨rfl,k⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨k,rfl⟩
  · rcases (by omega:j=26∨j=27∨j=28∨j=29∨j=30∨j=31∨j=32) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact known e1_26
    · exact known e1_27
    · exact known e1_28
    · exact known e1_29
    · exact known e1_30
    · exact known e1_31
    · exact known e1_32
  · rcases (by omega:j=9∨j=10∨j=11∨j=12∨j=13∨j=14∨j=15∨j=40) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact known e2_9
    · exact known e2_10
    · exact known e2_11
    · exact known e2_12
    · exact known e2_13
    · exact known e2_14
    · exact known e2_15
    · exact known e2_40
  · exact known e3_17
  · exact known e6_16
  rcases k with rfl|rfl|rfl
  · exact known e4_15
  · exact known e5_15
  exact known e8_15

def Safe (a:Nat) (P:Board) (x:Nat) := ¬goodAt a 8 (trigger a) P x

theorem exchange (lo:31≤a) (o:a%2=1) (s:Source a P)
    (p:Pair i j) (v:act a j y) :
    Safe a P i ∧ Safe a P y ∧ goodAt a 8 (trigger a) (cut a 8 P y) i := by
  have b:=p
  unfold Pair at b
  have v1:=v
  unfold act slot at v1
  have py:P y:=by
    by_cases d:y<a+9
    · exact low s (by (repeat' split at v1)<;>omega) d
    exact forced lo s (by (repeat' split at v1)<;>omega) (by (repeat' split at v1)<;>omega)
  have q:cut a 8 P i y:=⟨py,by unfold D;(repeat' split at v1)<;>omega⟩
  have r:cut a 8 P y i:=⟨low s (.inl (by omega)) (by omega),by unfold D;(repeat' split at v1)<;>omega⟩
  have t:=((start lo o s (show 1≤i by omega) (show i≤8 by omega)).step lo (by omega) v q).play lo
    (pairs (Jet.width P (2*a+1) 7) p)
  have t':Loss a 8 (trigger a) (cut a 8 (cut a 8 P y) i):=by
    rw [show cut a 8 (cut a 8 P y) i=cut a 8 (cut a 8 P i) y by
      funext z;apply propext;unfold cut;exact and_assoc.trans ((and_congr_right (fun _=>and_comm)).trans and_assoc.symm)]
    exact t
  exact ⟨fun w=>(recursion.mp w.2).2 ⟨_,q,t⟩,fun w=>(recursion.mp w.2).2 ⟨_,r,t'⟩,r,t'⟩

theorem denied (lo:31≤a) (o:a%2=1) (s:Source a P) (h:x<a+9) (e:x≠7) :
    Safe a P x := by
  by_cases z:x=0
  · subst x;exact fun w=>(recursion.mp w.2).1 (litZero lo s)
  by_cases l:a+2≤x
  · exact fun w=>(recursion.mp w.2).1 (litHigh lo s l h)
  by_cases k:x≤8
  · obtain ⟨j,p,t⟩:∃ j,Pair x j ∧ j≠40:=by
      by_cases s1:x=1
      · exact ⟨26,by unfold Pair;omega⟩
      by_cases s3:x=3
      · exact ⟨17,by unfold Pair;omega⟩
      by_cases s6:x=6
      · exact ⟨16,by unfold Pair;omega⟩
      exact ⟨15,by unfold Pair;omega⟩
    have a1:act a j (slot a j):=by rw [act,ite_eq_right t]
    exact (exchange lo o s p a1).1
  intro w
  have b:=s.1.1 x w.1
  unfold initial hole at b
  have q:∃ i j,Pair i j ∧ act a j x:=by
    by_cases l1:x<15
    · exact ⟨2,x,by unfold Pair;omega,by unfold act slot;(repeat' split)<;>omega⟩
    by_cases l2:x<a-8
    · exact ⟨2,40,by unfold Pair;omega,by rw [act,ite_eq_left rfl];omega⟩
    by_cases l3:x=a-1
    · exact ⟨2,15,by unfold Pair;omega,by unfold act slot;(repeat' split)<;>omega⟩
    by_cases l4:x=a
    · exact ⟨6,16,by unfold Pair;omega,by unfold act slot;(repeat' split)<;>omega⟩
    exact ⟨3,17,by unfold Pair;omega,by unfold act slot;(repeat' split)<;>omega⟩
  obtain ⟨i,j,p,v⟩:=q
  exact (exchange lo o s p v).2.1 w

#print axioms denied
end
end Interval.Eight.Port

