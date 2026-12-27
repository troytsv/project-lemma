import NearLineMiddleSwitchRailSpec
namespace NearPass.Switch.Rails
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q u b1 h1 : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing

theorem Post.drop (s : Size a c) (f : Post a c y r P) (u : r+1<y)
    (l : 0<i) (v : i<r) (m : Spine.secondPoint a i j) :
    Post a c y i (duo a c P (a+i) j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.top;unfold Spine.secondPoint at m
  have eq : Anchor.far a c (duo a c P (a+i) j)=Anchor.far a c P := by
    apply popEq
    intro z b w
    rw [duoEq]; refine ⟨And.left,fun p => ⟨p,?_⟩⟩
    have :=f.highC _ b w p;unfold D;omega
  refine ⟨duoFrame f.toFrame (by omega) (by omega),f.top,f.oddB,
    fun z b w=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.stock _ b w),
    fun z b=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.prefixB _ (by omega)),fun p=>p.1.2 (.inl rfl),fun p=>f.second p.1.1,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre,fun j l r=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.endB _ l r),
    ?_,fun z l r p=>f.highC _ l r p.1.1,by rw [eq];exact f.evenC,?_,fun p=>f.d0 p.1.1⟩
  · intro b v
    rw [duoEq,f.lowC _ v]; unfold D; omega
  intro z p
  have := p.1.2; unfold D at this; omega

theorem Post.out (s : Size a c) (f : Post a c y r P) (u : r<y)
    (l : 2*a+k a c≤i) (v : i<j) (_w : j<3*a+r) (p : P i) (q : P j)
    (m : j<3*a ∨ 3*a≤i) :
    Post a c y r (duo a c P i j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.top
  refine ⟨duoFrame f.toFrame (by omega) (by omega),f.top,f.oddB,
    fun z b w=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.stock _ b w),
    fun z b=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.prefixB _ b),fun p=>f.first p.1.1,fun p=>f.second p.1.1,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre,fun j l r=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.endB _ l r),
    fun z b=>(duoSame (by omega) (by omega) (by omega) (by omega)).trans (f.lowC _ b),fun z l r p=>f.highC _ l r p.1.1,
    ?_,fun z p=>f.roof z p.1.1,fun p=>f.d0 p.1.1⟩
  have := f.evenC
  rcases m with d|d
  · have n : Anchor.far a c (duo a c P i j)+2=Anchor.far a c P :=
      duoCount p q (by omega) l (by omega) (by omega) d (by omega) c
    omega
  unfold Anchor.far; rw [popEq (Q:=P) (fun z l r => (duoSame (by omega) (by omega) (by omega) (by omega)))]
  exact f.evenC

theorem other (s : Size a c) (f : Post a c y r P) (t : r<y)
    {u : Nat} (w : u≤r) (q : Trace P (3*a) (3*a+u) m)
    (update : ∀ i j, 2*a+k a c≤i → i<j → j<3*a+r →
      (j<3*a ∨ 3*a≤i ∧ j<3*a+u) →
      Post a c y r (duo a c P i j) →
      Trace (duo a c P i j) (3*a) (3*a+u) m → Family a c (duo a c P i j))
    (l : 2*a+k a c≤z) (b : z<3*a+u) (p : P z) :
    Hall.Answer a c (Family a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.top
  by_cases d : z<3*a
  · obtain ⟨i,j,⟨g,h,t',p,q',_⟩,m⟩ := arrange p l d f.evenC
    exact again p q' (by omega) (by omega) (by omega) m
      (update i j g h (by omega) (.inl t') (f.out s t g h (by omega) p q' (.inl t'))
        (q.byEq (fun z v w => duoSame (by omega) (by omega) (by omega) (by omega))))
  obtain ⟨i,g,h,p,q',m,v⟩ := q.partner (by omega) b p
  exact again p q' (by omega) (by omega) (by omega) m
    (update i (i+1) (by omega) (by omega) (by omega) (.inr ⟨g,h⟩)
      (f.out s t (by omega) (by omega) (by omega) p q' (.inr g))
      (v _ (fun z j r => duoBefore (by omega) (by omega))))


#print axioms Post.out
end
end NearPass.Switch.Rails
