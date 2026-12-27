import NearLineMiddleRidgeOneDuo
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem LastTwo.good (s : Size a c) (u : LastTwo a c P) : Loss a c off P := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have ke : k a c=a+1-c := rfl
  refine Anchor.solve (LastTwo a c) (fun Q v=>⟨fun z p=>by have := v.roof _ p;omega,v.free s,?_⟩) u
  intro z h p
  have b:=v.cross s (x:=a) (y:=2*a+k a c) (.inl ⟨rfl,rfl⟩)
  have e:=v.cross s (x:=a+1) (y:=2*a) (.inr ⟨rfl,rfl⟩)
  by_cases f : z=a
  · subst z;exact .inl (fun q=>(recursion.mp q).2 ⟨_,b.1⟩)
  by_cases g : z=a+1
  · subst z;exact .inl (fun q=>(recursion.mp q).2 ⟨_,e.1⟩)
  by_cases m : z<2*a
  · exact .inl (v.tag s (by omega) m p)
  by_cases j : z=2*a+k a c
  · subst z;exact .inl (fun q=>(recursion.mp q).2 ⟨_,b.2⟩)
  by_cases l : z=2*a
  · subst z;exact .inl (fun q=>(recursion.mp q).2 ⟨_,e.2⟩)
  have n : z≠2*a+1 := fun d=>v.gap (d ▸ p)
  have := v.roof _ p
  obtain ⟨i,d,q,r,w,y,a'⟩ := v.line.mate p (by omega) (by omega) (by omega)
  refine Anchor.again w y (by omega) (by omega) (by omega) a' ⟨duoFrame v.toFrame (by omega) (by omega),
    fun x h u=>?_,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr v.zero,
    fun j=>v.gap j.1.1,v.line.drop (by omega) (fun _ _ _=>duoBefore (by omega) (by omega)) r,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr v.tip,fun _ p=>v.roof _ p.1.1⟩
  rw [duoSame (by omega) (by omega) (by omega) (by omega),v.row _ h u]

theorem Cover.last (s : Size a c) (u : Cover a c P) : ¬goodAt a c off P (2*a-1) := by
  have := s.width;have := s.offset;have ke : k a c=a+1-c := rfl
  have := s.odd;have := s.even
  intro g
  let Q:=duo a c P (2*a-1) (a+k a c+1)
  have f (z : Nat) (h : 2*a≤z) (m : z<2*a+k a c) : Q z ↔ z≠2*a+1 := by
    unfold Q;rw [duoSame (by omega) (by omega) (by omega) (by omega),u.left _ h m]
  refine done (survives (u.row (a+k a c+1) (by omega) (by omega)) (by omega) (by omega))
    (LastTwo.good (P:=Q) s ⟨duoFrame u.toFrame (by omega) (by omega),?_,
      (f _ (by omega) (by omega)).mpr (by omega),fun p=>(f _ (by omega) (by omega)).mp p rfl,?_,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.start,?_⟩) g.2
  · intro z h l;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (u.row _ h l)]
  · intro z h l m;rw [f _ (by omega) (by omega),f _ (by omega) (by omega)];omega
  intro z p
  have := p.1.2;have := p.2;unfold D at *
  by_cases j : z<3*a
  · omega
  have := u.high _ p.1.1 (by omega);omega

#print axioms LastTwo.good
#print axioms Cover.last
end
end NearPass.Index
