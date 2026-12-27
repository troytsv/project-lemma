import NearLineMiddleAnchorGapSliceLast
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Hollow.lowB (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (f : Hollow a c r P) (pos : 0<y) (d : y<c-3) (p : P (a+y)) :
    won a c (cut a c P (a+y)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have m : U a P (c-2)=c-2 := by
    unfold U;rw [popfull (fun z b v=>f.get b (by omega) (by omega))];omega
  have t := f.get (z:=2*a-1) (by omega) (by omega) (by omega)
  by_cases h : T a P y%2=0
  · have b : 3≤y := by
      by_cases j : y<3
      · have q : T a P y=1 := popSingle (by omega) (by omega) f.origin
          (by intro z l v p;have n : z≠2*a+1 := fun e=>f.one (e ▸ p);omega)
        omega
      omega
    by_cases j : y≤c-5
    · exact done (survives (f.get (z:=a+(c-2)) (by omega) (by omega) (by omega)) (by omega) (by omega))
        (sliceWin s ll hl hh sl tl ol (f.trim s b j (by omega) (by omega) h) (.inl rfl))
    have u := f.get (z:=a+3) (by omega) (by omega) (by omega)
    apply done (survives u (by omega) (by omega))
    let Q := duo a c P (a+y) (a+3)
    have eb : above a Q+2=above a P := duoCount p u (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) c
    have low : U a Q (c-2)+2=U a P (c-2) := duoCount p u (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) c
    have := f.eb s
    have cnt : H a c Q 2 + 1 = 2*a-(a+k a c+2) := Spine.missingCount (i:=2*a-2)
      (by omega) (by omega) (fun z l v=>(duoSame (by omega) (by omega) (by omega) (by omega)).trans
        (f.row _ (by omega) v))
    have yes : ∀ z,z≤a+2 → a≤z → Q z := fun z d v=>
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.get v (by omega) (by omega))
    have last : Q (2*a-1) := (duoSame (by omega) (by omega) (by omega) (by omega)).mpr t
    refine sl.two (P:=Q) ⟨duoFrame f.toFrame (by omega) (by omega),yes _ (by omega) (by omega),
      yes _ (by omega) (by omega),(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.origin,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.two,?_⟩
      (by omega) (yes _ (by omega) (by omega)) last (by omega)
      (by omega) (by omega) (Guarded.lastH s last) (by omega)
    intro z q l
    have := f.roof _ q.1.1;have n:=q.1.2;have n':=q.2;unfold D at n n'
    have k : z≠2*a+1 := fun e=>f.one (e ▸ q.1.1)
    omega
  exact LowC.hitLow s ll f.toFrame (show U a P (c-2)%2=0 by omega)
    (by omega) (Guarded.lastH s t) t (by omega) p (f.get (by omega) (by omega) (by omega))
    f.origin (.inr (by omega))

theorem Hollow.midB (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (f : Hollow a c r P) (lo : c-2≤y) (hi : y≤a-5) :
    won a c (cut a c P (a+y)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  by_cases j : y≤k a c+3
  · apply done (survives (f.get (z:=a+3) (by omega) (by omega) (by omega)) (by omega) (by omega))
    change Loss a c off (duo a c P (a+y) (a+3))
    rw [swapped]
    have w := f.trim s (h:=3) (y:=y) (by omega) (by omega) lo j (by rw [f.beg])
    apply Pen.small s ll hl hh sl tl ol (l:=1) (m:=3) (y:=y)
    refine ⟨w.toFrame,by omega,by omega,rfl,rfl,by omega,j,.inr lo,w.cols,?_⟩
    intro z b
    constructor
    · intro p;exact ⟨w.bound _ p,fun n=>w.one (n ▸ p)⟩
    rintro ⟨v,e⟩
    by_cases h : z=2*a
    · exact h ▸ w.zero
    rw [show z=2*a+2 by omega];exact w.two
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show k a c≤y by omega)
  obtain ⟨h,d,w⟩ : ∃ h,(h=t ∨ h=t+1) ∧ T a P h%2=0 := by
    by_cases g : T a P t%2=0
    · exact ⟨_,.inl rfl,g⟩
    have v : pop P (2*a+3) (2*a+t)%2=1 := by
      have m := f.beg;unfold T at m g
      rw [Gap.add _ (j:=2*a+3) (by omega) (by omega)] at g;omega
    have p := ((f.wave.rb s) _ (by omega) (by omega) v).2.2.2
    refine ⟨_,.inr rfl,?_⟩
    unfold T at g ⊢;rw [← Nat.add_assoc,pop,ite_eq_left (show 2*a≤2*a+t by omega),bit1 p];omega
  apply done (survives (f.get (z:=a+h) (by omega) (by omega) (by omega)) (by omega) (by omega))
  change Loss a c off (duo a c P (a+(k a c+t)) (a+h))
  rw [swapped]
  exact sliceWin s ll hl hh sl tl ol (f.trim s (by omega) (by omega) lo (by omega) w) (by omega)
end
end NearPass.Anchor.Gap
