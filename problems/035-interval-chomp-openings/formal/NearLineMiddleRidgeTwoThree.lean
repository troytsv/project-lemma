import NearLineMiddleRidgeTwoTri
namespace NearPass.Index.Cliff
open Interval NearRim Band Hall Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1600000


theorem Tri.count (s : Size a c) (f : Tri a c P) : T a P (c-2)%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.cp.even (by omega)
  have d :=cutCount (x:=2*a+1) (l:=2*a) (r:=2*a+3) (by omega) (by omega)
    (P:=P) (by
      intro z l h
      refine ⟨fun p e=>f.no (e ▸ p),?_⟩
      intro w
      by_cases e : z=2*a
      · exact e.symm ▸ f.origin
      rw [show z=2*a+2 by omega];exact f.two)
  unfold T
  rw [Gap.add _ (j:=2*a+3) (by omega) (by omega),Gap.add _ (l:=2*a+3) (j:=2*a+(c-3)) (by omega) (by omega),
    pop0 (l:=2*a+(c-3)) (by intro z l _ p;have := f.roof _ p;omega)]
  omega

theorem Tri.free (s : Size a c) (f : Tri a c P) : AFree a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply LowC.aQuiet s (lowLaw s) (Table.highRule s) f.toFrame (f.low _ (by omega) (by omega))
  intro i v g h
  have o : H a c P i=2*a-(a+k a c+i) :=popfull (fun _ _ v=>f.high _ (by omega) v)
  rw [show i=c-2 by omega];exact .inr (f.count s)

theorem Tri.one (s : Size a c) (f : Tri a c P) : pair a c P (a+1) (2*a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have b:=f.low (a+1) (by omega) (by omega)
  let Q:=duo a c P (a+1) (2*a)
  have rk : ∀ z,Q z → z<2*a := by
    intro z p;have :=f.roof _ p.1.1;have :=p.1.2;have :=p.2;unfold D at *;omega
  have n : above a Q+1=above a P :=popDrop (by omega) (by omega) b (by
    intro z l h;unfold Q;rw [duoBefore (by omega) (by omega)];exact and_congr_right (fun _=>by omega))
  have frm : Frame a c Q:=duoFrame f.toFrame (by omega) (by omega)
  have :=f.odd
  apply both b f.origin (by omega) (by omega) (by omega)
  exact ((hallLaw s (lowLaw s) (Table.highRule s)).pure frm rk).mpr
    ⟨by omega,free0 s (lowLaw s) (Table.highRule s) frm ((duoSame (by omega) (by omega) (by omega)
      (by omega)).mpr (f.low _ (by omega) (by omega))) (fun p=>p.2 (.inl rfl))⟩

theorem Tri.shift (s : Size a c) (f : Tri a c P) (l : a+3≤i) (v : i+1<a+(c-3))
    (o : i%2=(a+3)%2) (p : P i) (q : P (i+1)) : Tri a c (duo a c P i (i+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have n : above a (duo a c P i (i+1))+2=above a P :=duoCount p q (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := f.odd
  refine ⟨duoFrame f.toFrame (by omega) (by omega),fun _ l h=>(duoSame (by omega) (by omega)
    (by omega) (by omega)).mpr (f.low _ l h), f.bp.drop (i:=i) (by omega)
      (fun _ _ _=>duoBefore (by omega) (by omega)) o,fun p=>f.empty p.1.1,
      fun _ l h=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.high _ l h),by omega,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.origin,fun p=>f.no p.1.1,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.two,?_,fun _ p=>f.roof _ p.1.1⟩
  intro z w d j
  rw [duoEq,duoEq,f.cp z w d j];apply and_congr_right;intro _;unfold D;omega

theorem Tri.win (s : Size a c) (h : Tri a c P) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply LowC.inductionOnBoard (Tri a c) _ h
  intro Q f
  refine ⟨fun z p=>by have :=f.roof _ p;omega,f.free s,?_⟩
  intro x l p
  have v:=f.roof _ p
  have last:=f.high (2*a-1) (by omega) (by omega)
  by_cases t : x=a
  · subst x
    exact .inl (oddZero (t:=2) s (lowLaw s) f.toFrame p (by omega) (by omega)
      (by unfold U;rw [popfull (by intro z l h;exact f.low _ l (by omega))];omega)
      (by unfold H;rw [popfull (by intro z l h;exact f.high _ (by omega) h)];omega)
      ⟨1,by omega,⟨survives (f.low _ (by omega) (by omega)) (by omega) (by omega),
        fun i v p=>p.2 (.inl (by omega))⟩,rfl⟩)
  by_cases g : x=a+1 ∨ x=2*a
  · rcases g with rfl|rfl
    · exact .inl (fun d=>(recursion.mp d).2 ⟨_,(f.one s).1⟩)
    exact .inl (fun d=>(recursion.mp d).2 ⟨_,(f.one s).2⟩)
  by_cases d : 2*a<x
  · have m : T a (cut a c Q x) (c-2)+1=T a Q (c-2):=dPop (by omega) (by omega) (by omega) p
    have :=f.count s
    apply Or.inl;apply oneTest (t:=c-2) s (lowLaw s) (f.toFrame.keep l)
      (survives f.origin (by omega) (by omega)) (survives last (by omega) (by omega)) (by omega)
    · unfold U;rw [cPop (by omega) (by omega)];exact f.oddLow s
    · omega
    exact Guarded.lastH s (survives last (by omega) (by omega))
  by_cases u : x=a+2
  · subst x
    exact .inl (fun d=>(recursion.mp d).2 ⟨_,(f.step s (by omega) (by omega) last).1⟩)
  by_cases j : a+(c-2)≤x
  · exact .inl (fun d=>(recursion.mp d).2 ⟨_,(f.step s j (by omega) p).2⟩)
  have :=show x≠a+(c-3) from fun w=>f.empty (w ▸ p)
  obtain ⟨i,l,u,o,p,q,d⟩:=f.bp.mate p (by omega) (by omega) (by omega)
  exact again p q (by omega) (by omega) (by omega) d (f.shift s l u o p q)

#print axioms Tri.win
end
end NearPass.Index.Cliff
