import NearLineMiddleRidgeOneTriNext
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem Tri.good (s : Size a c) (u : Tri a c h P) : Loss a c off P := by
  have := s.width;have := s.offset;have ke : k a c=a+1-c := rfl
  have hh:=(common s).hall
  refine Anchor.solve (Tri a c h) (fun Q w=>⟨?_,w.free s,?_⟩) u
  · intro z p;by_cases f : z<2*a
    · omega
    have := (w.tail _ (by omega)).mp p;omega
  intro x l p
  have := w.lo;have := w.hi;have := w.n;have := w.u
  have b : Q (2*a):=(w.tail _ (by omega)).mpr (by omega)
  have high : H a c Q h=1 := popSingle (by omega) (by omega) w.last
    (by intro z r j z';have : ¬z<2*a-1:=fun e=>w.top _ r e z';omega)
  by_cases d : 2*a≤x
  · have f := (w.tail _ d).mp p
    refine .inl (LowC.nearPair s hh w.toFrame ?_ w.n ?_ d (by omega) p b)
    · intro z p;left;by_cases f : z<2*a
      · omega
      have := (w.tail _ (by omega)).mp p;omega
    unfold T
    rw [Gap.add _ (j:=2*a+3) (by omega) (by omega),
      popSingle (l:=2*a) (r:=2*a+3) (by omega) (by omega) b
        (by intro z b d p;have := (w.tail _ b).mp p;omega),
      popSingle (l:=2*a+3) (by omega) (by omega) ((w.tail (2*a+3) (by omega)).mpr (by omega))
        (by intro z b d p;have := (w.tail _ (by omega)).mp p;omega)]
  by_cases f : x<a+4
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
    refine .inl (LowC.hitLow s (lowLaw s) w.toFrame w.u (by omega) high w.last
      (by omega) p (w.low _ (by omega) (by omega)) b ?_)
    by_cases z : i=0
    · exact .inl z
    right;unfold T;rw [popSingle (by omega) (by omega) b
      (by intro z b d p;have := (w.tail _ b).mp p;omega)]
  by_cases j : x=2*a-1
  · subst x;exact .inl (w.tailReply s)
  have n : pop Q a (a+4)=4 := by rw [popfull w.low];omega
  have m := Gap.add Q (l:=a) (j:=a+4) (r:=a+h) (by omega) (by omega)
  by_cases r : x<a+h
  · have k : pop Q (a+4) (a+h)%2=0:=by unfold U at *;omega
    obtain ⟨y,c',v,q,e⟩:=popOther (by omega) r p k
    obtain ⟨z,b',t,o⟩:=w.hold
    exact .inr ⟨_,survives q e (by omega),w.next s p q e.symm (by omega) (by omega) c' (by omega)
      (.inl ⟨r,v⟩) ⟨z,b',t,o,by omega⟩⟩
  by_cases no : ∃ z,a+k a c+3≤z ∧ z<2*a-1 ∧ cut a c Q x z
  · obtain ⟨z,b',t,o⟩:=no
    have k : pop (cut a c Q x) (a+h) (2*a-1)%2=0:=by
      have g:=Gap.add Q (l:=a) (j:=a+h) (r:=2*a) (by omega) (by omega)
      have l:=Gap.add Q (l:=a+h) (j:=2*a-1) (r:=2*a) (by omega) (by omega)
      have e : pop Q (2*a-1) (2*a)=1:=popSingle (by omega) (by omega) w.last (by intros;omega)
      have u : pop (cut a c Q x) (a+h) (2*a-1)+1=pop Q (a+h) (2*a-1):=dPop (by omega)
        (by omega) (by omega) p
      unfold above U at *;omega
    obtain ⟨y,c',v,q,e⟩:=popOther (by omega) t o k
    have ne : x≠y:=fun j=>q.2 (.inl j)
    exact .inr ⟨_,q,w.next s p q.1 ne (by omega) (by omega) (by omega) v
      (.inr ⟨by omega,c'⟩) ⟨z,b',t,o.1,fun h=>o.2 (.inl h.symm),e.symm⟩⟩
  exact .inl (w.jump s (by omega) (by omega) no)

#print axioms Tri.good
end
end NearPass.Index
