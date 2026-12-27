import NearLineMiddleAnchorGapRestClose
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure Hollow (a c r : Nat) (P : Board) extends Frame a c P where
  wave : Wave a c r P
  roof : ∀ z,P z → z<3*a-4
  row : ∀ z,a≤z → z<2*a → (P z ↔ z≠2*a-2)
  origin : P (2*a)
  one : ¬P (2*a+1)
  two : P (2*a+2)
  gap : ¬P (2*a+(c-3))

theorem Hollow.get (f : Hollow a c r P) (l : a≤z) (u : z<2*a) (n : z≠2*a-2) :
    P z := (f.row _ l u).mpr n

theorem Hollow.eb (s : Size a c) (f : Hollow a c r P) : above a P%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have h : above a P+1=2*a-a := Spine.missingCount (i:=2*a-2) (by omega) (by omega) f.row
  omega

theorem Hollow.beg (f : Hollow a c r P) : T a P 3=2 := by
  unfold T;rw [show 2*a+3=2*a+2+1 by omega,pop,ite_eq_left (show 2*a≤2*a+2 by omega),bit1 f.two,
    popSingle (by omega) (by omega) f.origin (fun z l u p=>by
      have : z≠2*a+1 := fun t=>f.one (t ▸ p);omega)]

theorem Hollow.front (s : Size a c) (f : Hollow a c r P) : T a P (c-3)%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.wave.low;have := f.wave.high;have := f.wave.odd
  have n := f.beg;unfold T at n ⊢
  have t := f.wave.right (2*a+(c-4)) (by omega) (by omega) (by omega)
  rw [show 2*a+(c-4)+1=2*a+(c-3) by omega] at t
  have x : ¬P (2*a+(c-4)) := fun p=>f.gap (t.mp p)
  have g := (f.wave.right.sub (j:=2*a+(c-4)) (Nat.le_refl _) (by omega) rfl).even (by omega)
  have h := f.wave.left.even (by omega)
  rw [show 2*a+(c-3)=2*a+(c-4)+1 by omega,pop,ite_eq_left (show 2*a≤2*a+(c-4) by omega),bit0 x,
    Gap.add _ (j:=2*a+3) (by omega) (by omega),
    Gap.add _ (l:=2*a+3) (j:=2*a+(r+1)) (by omega) (by omega),
    n,show 2*a+(r+1)=2*a+r+1 by omega,pop,ite_eq_left (show 2*a+3≤2*a+r by omega),bit0 f.wave.gap]
  rw [← Nat.add_assoc] at g;omega

theorem Hollow.rest (s : Size a c) (f : Hollow a c r P) :
    Rest a c r (duo a c P (2*a-1) (2*a+2)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.wave.low;have := f.wave.high;have := f.wave.odd
  let Q := duo a c P (2*a-1) (2*a+2)
  have eq : ∀ z,2*a+3≤z → z<3*a → (Q z ↔ P z) := by
    intro z l v;unfold Q;rw [duoEq]
    exact ⟨And.left,fun p=>⟨p,by have := f.roof _ p;unfold D;omega⟩⟩
  have n : above a Q+1=above a P := by
    unfold above Q duo;rw [cPop (by omega) (.inr (by omega))]
    exact dPop (by omega) (by omega) (by omega) (f.get (by omega) (by omega) (by omega))
  have t : H a c Q 2+1=H a c P 2 := by
    unfold H Q duo;rw [cPop (by omega) (.inr (by omega))]
    exact dPop (by omega) (by omega) (by omega) (f.get (by omega) (by omega) (by omega))
  have h : H a c P 2+1=2*a-(a+k a c+2) := Spine.missingCount (i:=2*a-2)
    (by omega) (by omega) (fun z l u=>f.row _ (by omega) u)
  have := f.eb s
  change Rest a c r Q
  refine ⟨duoFrame f.toFrame (by omega) (by omega),⟨f.wave.low,f.wave.high,f.wave.odd,
    f.wave.left.byEq (by omega) (fun z l v=>eq _ l (by omega)),fun p=>f.wave.gap p.1.1,
    f.wave.right.byEq (by omega) (fun z l v=>eq _ (by omega) (by omega)),fun p=>f.wave.zero p.1.1,
    f.wave.far.byEq (by omega) (fun z l v=>eq _ (by omega) v)⟩,
    fun _ q=>by have := f.roof _ q.1.1;omega,fun p=>p.1.2 (.inl rfl),
    fun _ j=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.get (by omega) (by omega) (by omega)),
    by omega,by omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.origin,?_⟩
  intro i l u p;have := p.2;unfold D at this;exact f.one (by rw [show 2*a+1=2*a+i by omega];exact p.1.1)

theorem Hollow.pair (s : Size a c) (f : Hollow a c r P) (p : P z) (h : 2*a+3≤z) :
    Answer a c (Hollow a c r) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.wave.low;have := f.wave.high;have := f.wave.odd
  have := f.roof _ p
  have n : z≠2*a+r := fun d=>f.wave.gap (d ▸ p)
  have n' : z≠2*a+k a c := fun d=>f.wave.zero (d ▸ p)
  obtain ⟨i,u,v,p,q,d,t⟩ : ∃ i, 2*a+3≤i ∧ i+1<3*a ∧ P i ∧ P (i+1) ∧
      (z=i ∨ z=i+1) ∧ ∀ Q : Board,
      (∀ z,2*a+3≤z → z<3*a → (Q z ↔ P z ∧ z≠i ∧ z≠i+1)) → Wave a c r Q := by
    by_cases l : z<2*a+r
    · obtain ⟨i,b,u,g,p,q,d⟩:=f.wave.left.mate p h l (by omega)
      refine ⟨i,b,by omega,p,q,d,?_⟩
      intro Q e
      exact ⟨f.wave.low,f.wave.high,f.wave.odd,
        f.wave.left.drop (by omega) (fun z l v=>e _ l (by omega)) g,
        fun p=>f.wave.gap ((e _ (by omega) (by omega)).mp p).1,
        f.wave.right.byEq (by omega) (fun z l v=>(e _ (by omega) (by omega)).trans
          (and_iff_left ⟨by omega,by omega⟩)),
        fun p=>f.wave.zero ((e _ (by omega) (by omega)).mp p).1,
        f.wave.far.byEq (by omega) (fun z l v=>(e _ (by omega) v).trans
          (and_iff_left ⟨by omega,by omega⟩))⟩
    by_cases l' : z<2*a+k a c
    · obtain ⟨i,b,u,g,p,q,d⟩:=f.wave.right.mate p (by omega) l' (by omega)
      refine ⟨i,by omega,by omega,p,q,d,?_⟩
      intro Q e
      exact ⟨f.wave.low,f.wave.high,f.wave.odd,
        f.wave.left.byEq (by omega) (fun z l v=>(e _ l (by omega)).trans
          (and_iff_left ⟨by omega,by omega⟩)),
        fun p=>f.wave.gap ((e _ (by omega) (by omega)).mp p).1,
        f.wave.right.drop (by omega) (fun z l v=>e _ (by omega) (by omega)) g,
        fun p=>f.wave.zero ((e _ (by omega) (by omega)).mp p).1,
        f.wave.far.byEq (by omega) (fun z l v=>(e _ (by omega) v).trans
          (and_iff_left ⟨by omega,by omega⟩))⟩
    obtain ⟨i,b,u,g,p,q,d⟩:=f.wave.far.mate p (by omega) (by omega) (by omega)
    refine ⟨i,by omega,u,p,q,d,?_⟩
    intro Q e
    exact ⟨f.wave.low,f.wave.high,f.wave.odd,
      f.wave.left.byEq (by omega) (fun z l v=>(e _ l (by omega)).trans
        (and_iff_left ⟨by omega,by omega⟩)),
      fun p=>f.wave.gap ((e _ (by omega) (by omega)).mp p).1,
      f.wave.right.byEq (by omega) (fun z l v=>(e _ (by omega) (by omega)).trans
        (and_iff_left ⟨by omega,by omega⟩)),
      fun p=>f.wave.zero ((e _ (by omega) (by omega)).mp p).1,
      f.wave.far.drop (by omega) (fun z l v=>e _ (by omega) v) g⟩

  apply again p q (by omega) (by omega) (by omega) d
  exact ⟨duoFrame f.toFrame (by omega) (by omega),t _ (fun z b u=>duoBefore (by omega) (by omega)),
    fun z q=>f.roof _ q.1.1,fun z l v=>(duoSame (by omega) (by omega) (by omega) (by omega)).trans (f.row _ l v),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.origin,
    fun q=>f.one q.1.1,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.two,
    fun q=>f.gap q.1.1⟩

theorem Hollow.clear (s : Size a c) (tl : TwoRowsLaw a c) (f : Hollow a c r P) :
    Loss a c off (duo a c P (2*a) (2*a+2)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.wave.low;have := f.wave.high;have := f.wave.odd
  let Q := duo a c P (2*a) (2*a+2)
  have eq : ∀ z,2*a+3≤z → z<3*a → (Q z ↔ P z) :=
    fun z b u=>duoSame (by omega) (by omega) (by omega) (by omega)
  have w : Wave a c r Q := ⟨f.wave.low,f.wave.high,f.wave.odd,
    f.wave.left.byEq (by omega) (fun z l v=>eq _ l (by omega)),fun p=>f.wave.gap p.1.1,
    f.wave.right.byEq (by omega) (fun z l v=>eq _ (by omega) (by omega)),fun p=>f.wave.zero p.1.1,
    f.wave.far.byEq (by omega) (fun z l v=>eq _ (by omega) v)⟩
  refine (tl (P:=Q) ⟨duoFrame f.toFrame (by omega) (by omega),fun _ q=>by have := f.roof _ q.1.1;omega,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.get (by omega) (by omega) (by omega)),
    fun p=>p.1.2 (.inl rfl)⟩).mpr (w.valid s ?_ ?_)
  · intro i l p;have d := p.1.2;have t := p.2;unfold D at d t
    exact f.one (by rw [show 2*a+1=2*a+i by omega];exact p.1.1)
  unfold above;rw [popEq (Q:=P) (fun z b u=>duoSame (by omega) (by omega) (by omega) (by omega))]
  exact f.eb s

end
end NearPass.Anchor.Gap
