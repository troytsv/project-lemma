import NearLineMiddleAnchorGapPost
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Post.hit (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (f : Post a c r y P)
    (b : a+3≤i) (t : i<2*a-1) (p : P i) : won a c (cut a c P i) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.mode;have := f.eb;have := f.ec
  obtain ⟨j,l,u,e,m⟩ : ∃ j,a+3≤j ∧ j≤a+4 ∧ i≠j ∧ min i j=a+3 := by
    by_cases g : i=a+3
    · exact ⟨a+4,by omega,by omega,by omega,by omega⟩
    exact ⟨a+3,by omega,by omega,g,by omega⟩
  have q : P j := (f.cols _ (by omega) (by omega)).mpr (by omega)
  let Q := duo a c P i j
  have B : ∀ z,z<2*a → z≠i → z≠j → P z → Q z :=
    fun z v w g r=>(duoSame (by omega) (by omega) w g).mpr r
  have twin : Twin a c 2 Q := by
    refine ⟨duoFrame f.toFrame (by omega) (by omega), B _ (by omega) (by omega) (by omega) (f.low s (i:=0) (by omega)),
      B _ (by omega) (by omega) (by omega) (f.low s (by omega)),
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.zero,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.two,?_⟩
    intro z w l
    have h := f.roof _ w.1.1
    have n : z≠2*a+1 := fun g=>f.one (g ▸ w.1.1)
    have g := w.1.2; have k := w.2; unfold D at g k;omega
  have b2 := B _ (by omega) (by omega) (by omega) (f.low s (i:=2) (by omega))
  have last' := B _ (by omega) (by omega) (by omega) (f.last s)
  have eb : above a Q+2=above a P := duoCount p q e (by omega) (by omega) (by omega) (by omega) (by omega) c
  have ht : H a c Q 2+(if a+k a c+2≤i then 1 else 0)=H a c P 2 := by
    split
    · exact popDrop (by omega) (by omega) p (fun z l r =>
        (duoBefore (by omega) (by omega)).trans (and_congr_right (fun _ => and_iff_left (by omega))))
    unfold H; rw [Nat.add_zero,popEq (Q:=P) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))]
  have tail : ∀ z,2*a-2≤z → z<2*a-1 → ¬Q z :=
    fun z l v r=>(by have := (f.cols _ (by omega) (by omega)).mp r.1.1;omega)
  apply done (survives q e.symm (by omega))
  change Loss a c off Q

  have := f.count s
  have hh2 : 3≤H a c Q 2 := by split at ht <;>omega
  by_cases h : a+k a c+2≤i
  · obtain ⟨x,h1,h2,d,w⟩:=Pen.swing s last' (i:=c-3) (by omega) (by omega)
      (B _ (by omega) (by omega) (by omega) (f.low s (by omega))) (fun z l v=>tail z (by omega) v)
    exact sl.two twin (by omega) b2 last' (by split at ht <;>omega) h1 h2 d w
  have hc : H a c Q 2%2=1 := by split at ht <;> omega
  have center : ∃ i, a+(c-2)≤i ∧ i<a+k a c+2 ∧ Q i := by
    by_cases v : i=a+c
    · exact ⟨a+c+1,by omega,by omega,B _ (by omega) (by omega) (by omega)
        ((f.cols _ (by omega) (by omega)).mpr (by omega))⟩
    exact ⟨a+c,by omega,by omega,B _ (by omega) (by omega) (by omega)
        ((f.cols _ (by omega) (by omega)).mpr (by omega))⟩
  by_cases z : a+(c-2)≤i
  · exact room s ll hl hh sl ⟨twin,by omega,b2,last',hc,hh2,tail,center,
      c-4,c-3,by omega,by omega,by omega,B _ (by omega) (by omega) (by omega) (f.low s (by omega)),
      B _ (by omega) (by omega) (by omega) (f.low s (by omega))⟩
  have cnt : U a Q (c-2)+2=U a P (c-2) := duoCount p q e (by omega) (by omega) (by omega)
    (by omega) (by omega) c
  rw [f.prefixB s (by omega)] at cnt
  refine outlet s ll hl hh sl ⟨twin,by omega,b2,last',hc,hh2,?_,by omega,center,?_⟩
  · obtain ⟨w,l,r,g⟩ : ∃ w,2*a-4≤w ∧ w≤2*a-3 ∧ w≠a+y := by
      by_cases v : y=a-4
      · exact ⟨2*a-3,by omega,by omega,by omega⟩
      exact ⟨2*a-4,by omega,by omega,by omega⟩
    exact ⟨w,l,by omega,B _ (by omega) (by omega) (by omega)
      ((f.cols _ (by omega) (by omega)).mpr (by omega)),
      fun z l v p=>by have := (f.cols _ (by omega) (by omega)).mp p.1.1;omega⟩
  obtain ⟨x,y,l,w,u,v,k⟩ : ∃ x y, c-5≤x ∧ x<y ∧ y<c-2 ∧ a+x≠i ∧ a+y≠i := by
    by_cases q : a+(c-5)=i
    · exact ⟨c-4,c-3,by omega,by omega,by omega,by omega,by omega⟩
    by_cases q' : a+(c-4)=i
    · exact ⟨c-5,c-3,by omega,by omega,by omega,q,by omega⟩
    exact ⟨c-5,c-4,by omega,by omega,by omega,q,q'⟩
  exact ⟨x,y,l,w,u,B _ (by omega) v (by omega) (f.low s (by omega)),
    B _ (by omega) k (by omega) (f.low s (by omega))⟩


theorem post (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (tl : TwoRowsLaw a c)
    (ol : OriginLaw a c) (f : Post a c r y P) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.mode;have := f.eb;have := f.ec
  have b0 : P a := f.low s (i:=0) (by omega)
  apply recursion.mpr;refine ⟨id,?_⟩
  rintro ⟨z,p,q⟩
  by_cases t : z<a
  · apply LowC.aQuiet s ll hl f.toFrame b0 _ z t ⟨p,q⟩
    intro i b h _
    by_cases j : i<c-4
    · obtain ⟨w,l,r,g⟩ : ∃ w,2*a-4≤w ∧ w≤2*a-3 ∧ w≠a+y := by
        by_cases v : y=a-4
        · exact ⟨2*a-3,by omega,by omega,by omega⟩
        exact ⟨2*a-4,by omega,by omega,by omega⟩
      have := LowC.oneAt (f.last s) (l:=a+k a c+i) (r:=2*a) (by omega) (by omega)
        (by omega) (by omega) h (show P w from (f.cols _ (by omega) (by omega)).mpr (by omega))
      omega
    right
    have e := f.ec; unfold T at *
    rw [Gap.add _ (j:=2*a+i) (by omega) (by omega),pop0 (l:=2*a+i)
      (fun z l v p=>by have := f.roof _ p;omega)] at e
    omega
  by_cases v : 2*a≤z
  · exact meetC s hh f.toFrame (fun z p=>by have := f.roof _ p;omega) f.eb f.ec b0 f.zero v p q
  by_cases b : z=a
  · subst z;exact LowC.pure0 s hh f.toFrame (fun z p=>by have := f.roof _ p;omega) f.eb p q
  by_cases b : z=2*a-1
  · subst z;exact f.tip s ll hl hh tl ol q
  by_cases d : a+3≤z
  · exact f.hit s ll hl hh sl d (by omega) p q
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
  have e : T a P i=1 := popSingle (by omega) (by omega) f.zero
    (fun z l u p=>by have : z≠2*a+1 := fun g=>f.one (g ▸ p);omega)
  exact LowC.hitLow s ll f.toFrame (show U a P (c-2)%2=0 by rw [f.prefixB s (by omega)];omega)
    (by omega) (Guarded.lastH s (f.last s)) (f.last s) (by omega) p (f.low s (by omega)) f.zero
    (.inr (by omega)) q

theorem Hollow.endB (s : Size a c) (f : Hollow a c r P) (m : y=a-4 ∨ y=a-3) :
    Post a c r y (duo a c P (a+y) (a+(c-2))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.wave.low;have := f.wave.high;have := f.wave.odd
  let Q := duo a c P (a+y) (a+(c-2))
  have eq : ∀ z,2*a≤z → (Q z ↔ P z ∧ z<2*a+(c-2)) := by
    intro z b;unfold Q;rw [duoEq];apply and_congr_right;intro p;have := f.roof _ p;unfold D;omega
  have w : ∀ z,Q z → z<2*a+(c-4) := by
    intro z p
    by_cases l : z<2*a
    · omega
    obtain ⟨q,b⟩:=(eq z (by omega)).mp p
    have n : z≠2*a+(c-3) := fun e=>f.gap (e ▸ q)
    have j := f.wave.right (2*a+(c-4)) (by omega) (by omega) (by omega)
    rw [show 2*a+(c-4)+1=2*a+(c-3) by omega] at j
    have n' : z≠2*a+(c-4) := fun e=>f.gap (j.mp (e ▸ q))
    omega
  have k' : above a Q+2=above a P := duoCount
    (f.get (by omega) (by omega) (by omega)) (f.get (by omega) (by omega) (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := f.eb s
  change Post a c r y Q
  refine ⟨duoFrame f.toFrame (by omega) (by omega),m,?_,by omega,?_,
    (eq _ (by omega)).mpr ⟨f.origin,by omega⟩,fun p=>f.one p.1.1,
    (eq _ (by omega)).mpr ⟨f.two,by omega⟩,w,?_⟩
  · intro z l u;unfold Q;rw [duoBefore (by omega) (by omega),f.row z l u];omega
  · unfold T; rw [Gap.add _ (j:=2*a+(c-3)) (by omega) (by omega),
      pop0 (l:=2*a+(c-3)) (fun z l _ p=>by have := w z p;omega),
      popEq (Q:=P) (fun z l u=>(eq z l).trans (and_iff_left (by omega))),Nat.add_zero]
    exact f.front s
  refine ⟨2*a+r,by omega,by omega,by omega,?_,fun p=>f.wave.gap p.1.1.1.1,?_⟩
  · intro i l u t
    by_cases j : i=2*a+1
    · subst i
      exact iff_of_false (fun p=>f.one p.1.1.1.1) (fun p=>p.2 (.inl (by omega)))
    rw [duoSame (by omega) (by omega) (by omega) (by omega),duoSame (by omega) (by omega) (by omega) (by omega),
      eq _ (by omega),eq _ (by omega),f.wave.left _ (by omega) u (by omega)]
    exact and_congr_right (fun _=>by omega)
  rw [Nat.add_assoc]
  exact f.wave.right.restrict (i:=2*a+(c-2)) (by omega)
    (fun z b u=>(duoSame (by omega) (by omega) (by omega) (by omega)).trans (eq _ (by omega))) (by omega)
end
end NearPass.Anchor.Gap
