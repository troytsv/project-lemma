import ForkDryMain
import CrestPassDawnFall
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
open FifthHigh
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000


theorem Dry.ends (s : Bounds a c k m) (h : Dry a c k m i P)
    (n : ¬P (4*a+k+m)) : Answer a c P (3*a+(k+m)) (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.lo;have :=h.hi
  let R:=duo a c P (3*a+(k+m)) (4*a)
  have hm:= (h.q (k+m) (by omega)).mpr (by omega)
  have ao : P (4*a):=by rw [show 4*a=3*a+a by omega,h.q _ (by omega)];omega
  have f : Room a c (3*a) R:=kept s.toSize h.f (by omega) (by omega)
  have q (z) (l : z<a) : R (3*a+z) ↔ z≠i ∧ z≠k+m := by
    unfold R;rw [duo_eq,h.q _ (by omega)];unfold Gone D;omega
  have d : hs a R%2=1 := by
    unfold R duo hs
    rw [←Narrow.toggle (by omega) (by omega) (show cut a c P (3*a+(k+m)) (4*a) from
      ⟨ao,by unfold D;omega⟩) c,←Narrow.toggle (by omega) (by omega) hm c]
    change (hs a P+1+1)%2=1
    rw [h.countQ s]
  have cap : Fork.upper a k m i R := by
    intro x p l
    have : x≠4*a+k+m :=fun e=>n (e ▸ p.1.1)
    have :=h.cap _ p.1.1;have :=p.2;unfold D at this;omega
  have tip : R (4*a+1):=⟨⟨h.one,by unfold D;omega⟩,by unfold D;omega⟩
  have o : ys a k R%2=1 := by
    unfold ys
    rw [popEq (Q:=P) (by
      intro x l u;unfold R;rw [duo_eq];apply and_iff_left_of_imp;intro p
      have : x≠4*a+k+m :=fun e=>n (e ▸ p)
      unfold Gone D;omega)]
    exact h.right
  refine ⟨hm,⟨ao,by unfold D;omega⟩,?_⟩
  by_cases b : 4≤i
  · apply Fork.More.Forked.loss s (P:=R) (i:=i)
    refine ⟨f,b,h.hi,fun _ l=>q _ (by omega),d,cap,tip,?_,o⟩
    unfold Fork.xs
    rw [popEq (Q:=P) (by intro z l v;unfold R;rw [duo_eq];exact and_iff_left (by unfold Gone D;omega))]
    exact h.left
  refine Dawn.fall (P:=R) s (evenTop s) (closeBoth s).1 (closeBoth s).2
    ⟨f,⟨⟨(h.q 0 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
      (q _ (by omega)).mpr (by omega),tip,fun z p l=>by have :=cap _ p l;omega⟩
    d o (by rw [q _ (by omega)];omega) (by unfold Night;rw [q _ (by omega)];omega)

theorem Dry.hm (s : Bounds a c k m) (h : Dry a c k m i P) :
    ¬goodAt a c off P (3*a+(k+m)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.lo;have :=h.hi
  by_cases e : P (4*a+k+m)
  · apply Answer.reject (h.even s (j:=k+m) (by omega) (by omega) ((h.q _ (by omega)).mpr (by omega)) ?_)
    have d:=popDrop (Q:=cut a c P (3*a+(k+m))) (by omega:4*a+k+1≤4*a+k+m)
      (by omega:4*a+k+m<5*a) e (by intro z l v;unfold cut;apply and_congr_right;intro p;unfold D;omega)
    have :=h.right;unfold ys at *;omega
  exact (h.ends s e).reject

#print axioms Dry.ends
#print axioms Dry.hm
end
end Screen.DuoPass.Middle
