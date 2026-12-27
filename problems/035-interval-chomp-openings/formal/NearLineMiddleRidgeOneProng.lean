import NearLineMiddleRidgeOneProngPair
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem Prong.good (s : Size a c) (u : Prong a c h P) : Loss a c off P := by
  have := s.width;have := s.offset;have := s.even;have := u.lo;have := u.hi;have := u.even
  have ke : k a c=a+1-c := rfl
  have low (z : Nat) (l : a≤z) (r : z<a+4) := (u.low _ l (by omega)).mpr (by omega)
  have last := (u.high (2*a-1) (by omega) (by omega)).mpr (by omega)
  have top (z : Nat) (l : a+k a c+(c-3)≤z) (r : z<2*a-1) (p : P z) : False := by
    have := (u.high _ (by omega) (by omega)).mp p;omega
  have n : U a P (c-3)+1=a+(c-3)-a := cutCount (x:=a+h) (by omega) (by omega)
    (fun _ b r=>u.low _ b (by omega))
  by_cases t : h=4
  · refine Tri.good (h:=c-3) s ⟨u.toFrame,by omega,by omega,low,last,top,⟨2*a-3,by omega,by omega,
      (u.high _ (by omega) (by omega)).mpr (by omega)⟩,u.n,by omega,?_⟩
    intro z l;rw [u.tail _ l];omega
  have tc := doubleCount u.tail (by omega) (by omega : 0<a)
  have free : AFree a c P := by
    apply LowC.aQuiet s (lowLaw s) (Table.highRule s) u.toFrame (low _ (by omega) (by omega))
    intro x r v q
    by_cases d : x<c-3
    · have := LowC.oneAt (u.high (2*a-3) (by omega) (by omega) |>.mpr (by omega))
        (l:=a+k a c+x) (r:=2*a) (by omega) (by omega) (by omega) (by omega) v q
      omega
    right;have := doubleCount u.tail (by omega) (by omega : 0<x);omega
  refine recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,w⟩
  by_cases l : x<a
  · exact free x l ⟨p,w⟩
  by_cases b : 2*a≤x
  · have := (u.tail _ b).mp p
    refine LowC.nearPair s (common s).hall u.toFrame ?_ u.n (by omega) b (by omega) p
      ((u.tail _ (by omega)).mpr (by omega)) w
    intro z p;left;by_cases j : z<2*a
    · omega
    have := (u.tail _ (by omega)).mp p;omega
  by_cases f : x<a+4
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : a≤x)
    refine u.tag s i (by omega) p ?_ w
    by_cases j : i=0
    · exact .inl j
    have := doubleCount u.tail (by omega) (by omega : 0<i);omega
  by_cases g : x=2*a-1
  · subst x;exact u.last s w
  by_cases g : x=a+(c-3)
  · subst x;exact u.gap s w
  exact u.tri s (by omega) (by omega) (by omega) g p w

#print axioms Prong.good
end
end NearPass.Index
