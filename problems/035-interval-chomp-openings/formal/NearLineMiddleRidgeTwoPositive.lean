import NearLineMiddleRidgeTwoSlide
namespace NearPass.Index.Cliff
open Interval NearRim Band Hall Anchor Anchor.Pen Two
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1600000


theorem preserve (s : Size a c) (f : Regular a c l t P)
    (p : P z) (d : 2*a<z) : ∃ y, 2*a<y ∧ y<3*a ∧ cut a c P z y ∧ Regular a c l t (duo a c P z y) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  have b : z<2*a+k a c+t := by
    have := f.bound z p;have y : z≠2*a+k a c+t := fun h => f.empty (h ▸ p);omega
  by_cases e : z<2*a+t
  · obtain ⟨y,b',v,q,n,t'⟩ := f.toTrail.lowC s p d e
    refine ⟨_,by omega,by omega,survives q n (by omega),⟨t',fun p => f.empty p.1.1,
      ?_,?_,fun g p => f.start g p.1.1⟩⟩
    · change pop (duo a c P z y) _ _%2=0
      rw [popEq (Q:=P) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))]
      exact f.tail
    intro j h
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.guard j.1.1 h.1.1)
  obtain ⟨y,b',v,q,n,_,g⟩ := safeMate (u:=2*a+k a c+t-2) (v:=2*a+k a c+t-1)
    s (by omega) (by omega) (by omega) (by omega) (by omega) f.tail p (by omega) b
  refine ⟨_,by omega,by omega,survives q n (by omega),⟨
    f.toTrail.pair s d (by omega) (by omega) (by omega) (.inr (.inr ⟨by omega,b'⟩)),
    fun p => f.empty p.1.1,?_,fun j h => g h.1.1 (f.guard j.1.1 h.1.1) h,
    fun d p => f.start d p.1.1⟩⟩
  have n' := duoCount (a:=a) p q n.symm (by omega : 2*a+t≤z) b b' v (by omega) c
  have := f.tail
  change pop (duo a c P z y) _ _%2=0
  omega

theorem Slide.origin (f : Slide a c t P R) : P (2*a) := (f.eq _ (by omega)).mpr f.reg.origin

theorem Slide.pos (s : Size a c) (f : Slide a c t P R) (p : P z) (l : 2*a<z) :
    Answer a c (fun Q=>∃ R, Slide a c t Q R) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.reg.low;have :=f.reg.high;have :=f.reg.even
  obtain ⟨y,h,v,q,g⟩ := preserve s f.reg ((f.eq _ (by omega)).mp p) l
  have := f.bound _ p
  refine .inr ⟨y,⟨(f.eq _ (by omega)).mpr q.1,q.2⟩,duo a c R z y,
    duoFrame f.toFrame (by omega) (by omega),g,?_,?_⟩
  · intro i d u;change duo a c P z y i ↔ _;rw [duoSame (by omega) (by omega) (by omega) (by omega),f.row i d u]
  intro i d;change duo a c P z y i ↔ _;rw [duoEq,duoEq,f.eq _ d]

theorem Slide.noZero (s : Size a c) (tl : TwoRowsLaw a c) (f : Slide a c t P R) :
    won a c (cut a c P (2*a)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.reg.low;have :=f.reg.high
  let Q := cut a c P (2*a)
  have r : Rows a c Q := ⟨f.toFrame.keep (by omega),fun z q => by have :=f.bound _ q.1;omega,
    survives (f.get s (by omega) (by omega)) (by omega) (by omega),fun p => p.2 (.inl rfl)⟩
  intro e
  have o : above a Q=above a P := cPop (by omega) (by omega)
  rcases (tl r).mp e with h|⟨_,g,_,v,_⟩
  · have := h.evenB;have := f.eb s;omega
  obtain ⟨b,p,m⟩ := leftMax (show Hall.L a c Q ≠ 0 by omega)
  have u : t≤b := by
    by_cases j : b<t
    · rw [←tAll (t:=t) (by omega) (fun i r => Nat.lt_of_le_of_lt (m _ r) j)] at g
      have n : T a Q t+1=T a P t := dPop (by omega) (by omega) (by omega) f.origin
      have := f.reg.toTrail.ec;rw [←f.sameT] at this;omega
    omega
  have j := p.1
  have z := v b (by omega) (by omega)
  have e1 : T a Q b%2=0 := by
    rw [←tAll (t:=b+1) (by omega) (fun i r => Nat.lt_succ_of_le (m _ r))] at g
    unfold T at *
    rw [←Nat.add_assoc,pop,ite_eq_left (show 2*a≤2*a+b by omega),bit1 p.2] at g
    omega
  obtain ⟨i,z',v'⟩ := vPoint s (show V a c Q b≠0 by have := z e1; omega)
  have d := f.bound _ z'.2.1
  omega

#print axioms Slide.pos
end
end NearPass.Index.Cliff
