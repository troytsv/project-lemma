import NearLineEdgeHingeCore
namespace NearPass.Hinge.Parcel
open Interval NearRim Band Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1200000



theorem Second.center (s : Size a c) (f : Second a c y r b P)
    (l : a+(c-2)≤i) (u : i<j) (v : j<a+2*(c-1)) (p : P i) (q : P j)
    (it : Neutral a c (duo a c P i j))
    (part : ∀ z,3*a≤z → z<3*a+min r (y-2) → z%2=(3*a)%2 →
      P z → (3*a+(j-(a+(c-1)))≤z ↔ 3*a+(j-(a+(c-1)))≤z+1))
    (cap : r=y → j≤a+(c-1)+(y-2)) :
    Second a c y r b (duo a c P i j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.le;have := f.top;have := f.even;have := f.evenR
  have := f.stock.stop;have := f.limit;have := f.stock.odd
  let Q :=duo a c P i j
  have same : ∀ z,a≤z → z<a+(c-2) → (Q z ↔ P z) := by
    intro z _ _;exact duoSame (by omega) (by omega) (by omega) (by omega)
  have stock : Stock a c b Q := by
    refine ⟨f.stock.pos,f.stock.stop,f.stock.odd,(same _ (by omega) (by omega)).mpr f.stock.edge,
      f.stock.aligned.byEq (by omega) (fun z g w=>same _ (by omega) w),?_,
      fun z h r=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.stock.high _ h r)⟩
    have d : pop Q (a+(c-2)) (a+2*(c-1))+2=pop P (a+(c-2)) (a+2*(c-1)) :=
      duoCount p q (by omega) l (by omega) (by omega) v (by omega) c
    have := f.stock.center; omega
  have none (z) (h : 2*a+k a c≤z) (r : z<3*a) (a' : Q z) : False := by
    have := a'.2;unfold D at this;omega
  have after (z) (h : 3*a≤z) (n : z<3*a+r) :
      Q z ↔ P z ∧ 3*a+(j-(a+(c-1)))≤z := by
    unfold Q;rw [duoEq];apply and_congr_right;intro _;unfold D;omega
  refine ⟨duoFrame f.toFrame (by omega) (by omega),f.low,f.le,f.top,f.even,f.evenR,stock,
    fun _ _=>(same _ (by omega) (by omega)).mpr (f.prefixB _ (by omega)),?_,
    fun _ _ a'=>False.elim (none _ (by omega) (by omega) a'),?_,fun _ g=>f.roof _ g.1.1,
    fun g=>f.gap g.1.1,fun g=>f.first g.1.1,
    f.aligned.byEq (by omega) (fun z l r=>same _ (by omega) (by omega)),
    ⟨(same _ (by omega) (by omega)).mpr f.pre.1,(same _ (by omega) (by omega)).mpr f.pre.2⟩,
    f.shifted.byEq (by omega) (fun z l r=>same _ (by omega) (by omega)),?_,?_,f.limit,
    it,f.light.2.1,fun g z l r=>(same _ (by omega) r).mpr (f.light.2.2 g.1.1 _ l r)⟩
  · intro t h
    rw [duoEq,f.lowC t h];unfold D;omega
  · unfold far;rw [pop0 none]
  · intro z l h o
    change Q z ↔ Q (z+1)
    rw [after _ l (by omega),after _ (by omega) (by omega),←f.strip z l h o]
    exact and_congr_right (part z l h o)
  intro eq
  exact ⟨(after _ (by omega) (by omega)).mpr ⟨(f.tail eq).1, by have :=cap eq;omega⟩,fun p=>(f.tail eq).2 p.1.1⟩

theorem Second.mate (s : Size a c) (f : Second a c y r b P)
    (l : a+(c-2)≤z) (v : z<a+2*(c-1)) (p : P z) (d : r=y → z≤a+(c-1)+(y-2)) :
    Hall.Answer a c (Family a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.le;have := f.top;have := f.even;have := f.evenR
  obtain ⟨u,g,h,o,w,t,bound⟩:=f.light.1
  by_cases e : z<a+u
  · obtain ⟨i,j,⟨n,k,m,p,q,_⟩,hit⟩:=arrange p l e w
    refine again p q (by omega) (by omega) (by omega) hit
      (.inr ⟨y,r,b,f.center s n k (by omega) p q ?_ ?_ ?_⟩)
    · have cnt :=duoCount (a:=a) p q (by omega) n (by omega) (by omega) m (by omega) c
      refine ⟨u,g,h,o,by omega,t.byEq (by omega) ?_,fun _ j p=>bound _ j p.1.1⟩
      intro z _ _;exact duoSame (by omega) (by omega) (by omega) (by omega)
    · intro x h _ _ p;have :=bound _ h p;omega
    intro eq;have :=bound _ (by omega) (f.tail eq).1;omega
  obtain ⟨i,n,k,m,p,q,hit⟩:=t.mate p (by omega) v (by omega)
  refine again p q (by omega) (by omega) (by omega) hit
    (.inr ⟨y,r,b,f.center s (by omega) (by omega) k p q ?_ ?_ ?_⟩)
  · refine ⟨u,g,h,o,?_,t.drop (i:=i) (by omega) (fun _ _ _=>duoBefore (by omega) (by omega)) m,
      fun _ j p=>bound _ j p.1.1⟩
    rw [popEq (Q:=P) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))]
    exact w
  · intro x h _ o _;omega
  intro eq;have :=d eq;omega

#print axioms Second.mate
end
end NearPass.Hinge.Parcel
