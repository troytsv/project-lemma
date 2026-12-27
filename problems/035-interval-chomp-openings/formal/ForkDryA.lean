import ForkDryEnds
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
open FifthHigh
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000


theorem Dry.a0 (s : Bounds a c k m) (h : Dry a c k m i P) :
    ¬goodAt a c off P (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.lo;have :=h.hi
  by_cases e : P (4*a+k+m)
  case neg =>exact ((h.ends s e).flip (by unfold D;omega)).reject
  rintro ⟨p,d⟩
  let R:=cut a c P (4*a)
  have f : Room a c (3*a) R:=⟨h.f.toReady.keep s.toSize (by omega),fun t l v=>⟨h.f.haveAt t l v,by unfold D;omega⟩⟩
  have q (z) (l : z<a) : R (3*a+z) ↔ z≠i := by
    unfold R cut;rw [h.q _ (by omega),and_iff_left (by unfold D;omega)]
  have z : hs a R%2=0 := by
    unfold R hs;rw [←Narrow.toggle (by omega) (by omega) p c]
    change (hs a P+1)%2=0;rw [h.countQ s]
  have q0 : R (3*a) := ⟨(h.q 0 (by omega)).mpr (by omega),by unfold D;omega⟩
  have q1 : R (3*a+1):=(q _ (by omega)).mpr (by omega)
  have two : R (3*a+2):=(q _ (by omega)).mpr (by omega)
  have tip : R (4*a+1):=⟨h.one,by unfold D;omega⟩
  by_cases b : 4≤i
  · let W:=cut a c R (3*a+2)
    have odd : hs a W%2=1:=by unfold W;rw [Dawn.dual s two (by omega) (by omega)];omega
    have o : ys a k W%2=1 := by
      unfold ys;rw [popEq (Q:=P) (by
        intro x l u;change duo a c P (4*a) (3*a+2) x ↔ P x
        rw [duo_eq];apply and_iff_left_of_imp;intro g;have :=h.cap _ g (by omega);unfold Gone D;omega)]
      exact h.right
    refine (Interval.recursion.mp d).2 ⟨_,two,Dawn.bright (P:=W) s (evenTop s) (closeBoth s).1
      ⟨⟨kept s.toSize h.f (by omega) (by omega),
        ⟨q0,by unfold D;omega⟩,⟨q1,by unfold D;omega⟩,⟨tip,by unfold D;omega⟩,?_⟩,
        fun p=>p.2 (.inl rfl),odd,o⟩ ⟨?_,3,⟨by omega,by omega,?_,?_⟩,.inl rfl⟩⟩
    · intro x p l
      have :=h.cap _ p.1.1;have :=p.1.2;have :=p.2;unfold D at *;omega
    · intro j l u;exact ⟨(q _ (by omega)).mpr (by omega),by unfold D;omega⟩
    · exact ⟨(q _ (by omega)).mpr (by omega),by unfold D;omega⟩
    intro j l u r;have :=r.2;unfold D at this;omega
  have rail : Rail a c k R := by
    refine ⟨f,q0,q1,tip,?_⟩
    intro x p l;have :=h.cap _ p.1;have :=p.2;unfold D at this;omega
  have o : ys a k R%2=1 := by
    unfold ys;rw [popEq (P:=R) (Q:=P) (fun _ l u=>and_iff_left (by unfold D;omega))]
    exact h.right
  obtain ⟨j,v,w⟩:=Dawn.branch s rail z (fun j l u=>(q _ (by omega)).mpr (by omega))
    (i:=2) ⟨by omega,by omega,two,by intros;omega⟩ rfl
    (by intro x p l;have :=h.cap _ p.1 (by omega);omega) o
  exact (Interval.recursion.mp d).2 ⟨_,v,w⟩

#print axioms Dry.a0
end
end Screen.DuoPass.Middle
