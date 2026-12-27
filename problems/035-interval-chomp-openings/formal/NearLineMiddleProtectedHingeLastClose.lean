import NearLineMiddleProtectedHingeLast
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem Last.next (s : Size a c) (u : Last a c t P)
    (h : a+k a c≤x) (d : x+1<2*a-1) (m : x%2=(a+k a c)%2)
    (p : P x) (q : P (x+1)) : Last a c t (duo a c P x (x+1)) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := u.top;have ke : k a c=a+1-c := rfl
  have n : above a (duo a c P x (x+1))+2=above a P := duoCount p q (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) c
  have := u.even
  refine ⟨⟨duoFrame u.toFrame (by omega) (by omega),u.odd,u.high,u.low,u.start,u.top,u.parity,by omega,
      fun i l=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.row _ l),?_⟩,
      fun e=>u.last e.1.1,u.edge.drop (by omega)
        (fun _ _ _=>duoBefore (by omega) (by omega)) m⟩
  intro z j;rw [duoEq,u.right _ j];unfold D;omega

theorem Last.good (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : Last a c t P) : Loss a c off P := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have ke : k a c=a+1-c := rfl
  refine Anchor.solve (Last a c t) (fun Q f=>⟨?_,?_,?_⟩) u
  · intro z p;by_cases h : z<2*a
    · omega
    have := f.aboveC s (by omega) p;omega
  · exact LowC.aQuiet s ll hl f.toFrame (f.row 0 (by omega)) (fun _ _ _ p=>False.elim (f.last p))
  intro z h p
  by_cases v : 2*a≤z
  · exact .inl (f.pair s (hallLaw s ll hl) v p)
  have ne : z≠2*a-1 := fun g=>f.last (g ▸ p)
  by_cases d : a+k a c≤z
  · obtain ⟨i,b,q,m,g,w,y⟩:=f.edge.mate p d (by omega) (by omega)
    exact Anchor.again g w (by omega) (by omega) (by omega) y (f.next s b q m g w)
  by_cases r : a+(c-2)≤z
  · exact .inl (f.center s ll hl p r (by omega))
  have bp : pairs Q a (a+(c-2)) := by
    intro x l e o
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
    rw [Nat.add_assoc];exact iff_of_true (f.row _ (by omega)) (f.row _ (by omega))
  obtain ⟨i,b,q,m,g,w,y⟩:=bp.mate p h (by omega) (by omega)
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le b
  have e := both (a:=a) (c:=c) g w (by omega) (by omega) (by omega)
    (f.dual s ll hl (i:=t) (by omega) (by omega))
  apply Or.inl
  rcases y with rfl|rfl
  · exact fun y=>(recursion.mp y).2 ⟨_,e.1⟩
  exact fun y=>(recursion.mp y).2 ⟨_,e.2⟩

#print axioms Last.good
end
end NearPass.Hinge
