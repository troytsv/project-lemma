import NearLineMiddleAnchorGapNode
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Node.twin (s : Size a c) (f : Node a c l v P)
    (i1 : a+2≤i) (i2 : i<2*a) (j1 : a+2≤j) (j2 : j<2*a)
    (d : 1<l ∧ m=1 ∧ min i j=a+2 ∨ l=1 ∧ v=2 ∧ m=2 ∧ min i j=a+3) :
    Twin a c m (duo a c P i j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos; have := f.top; have := f.odd; have := f.mode
  have q : P (2*a+m) := by
    rcases d with ⟨g,rfl,_⟩|⟨g,e,rfl,_⟩
    · exact f.front _ g
    rcases f.mode with q|q
    · omega
    exact q.2.2
  refine ⟨duoFrame f.toFrame (by omega) (by omega),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.b0,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.b1,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.c0,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr q,?_⟩
  intro z p b
  have := f.roof _ p.1.1
  have n : z≠2*a+l := fun g => f.hole (g ▸ p.1.1)
  have := p.1.2;have := p.2;unfold D at *;omega

theorem Node.pair (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (f : Node a c l v P)
    (p : P i) (q : P j) (n : i≠j) (u : i<a+(c-2) ∨ i=2*a-2 ∧ P (a+(c-3)))
    (e : j<a+(c-2)) (g : 1<l ∧ min i j=a+2 ∨ l=1 ∧ v=2 ∧ min i j=a+3) :
    Loss a c off (duo a c P i j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos; have := f.top; have := f.odd; have := f.mode
  let Q := duo a c P i j
  change Loss a c off Q
  have b : above a Q+2=above a P :=
    duoCount p q n (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := f.eb; have := f.low
  have last : Q (2*a-1) := (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.last s)
  have count := f.cnt s
  obtain ⟨t,d,k',h,o,r⟩ : ∃ t, c-3≤t ∧ t≤c-2 ∧ U a Q t%2=0 ∧ H a c Q t=1 ∧
      H a c Q 2+(if t=c-3 then 1 else 0)=H a c P 2 := by
    rcases u with u|⟨u,t⟩
    · have m : U a Q (c-2)+2=U a P (c-2) :=
        duoCount p q n (by omega) u (by omega) e (by omega) c
      refine ⟨c-2,by omega,by omega,by omega,Guarded.lastH s last,?_⟩
      rw [ite_eq_right (by omega : c-2≠c-3),Nat.add_zero]
      exact popEq (fun z b r => duoSame (by omega) (by omega) (by omega) (by omega))
    have m : U a Q (c-3)+1=U a P (c-3) :=
      popDrop (by omega) (by omega) q (fun z b r => (duoBefore (by omega) (by omega)).trans
        (and_congr_right (fun _ => and_iff_right (by omega))))
    have t' := flip t
    rw [show c-3+1=c-2 by omega] at t'
    refine ⟨c-3,by omega,by omega,by omega,Pen.singleton s (by omega) last
      (fun z l r p => by have := p.1.2;unfold D at this;omega),?_⟩
    rw [ite_eq_left rfl]
    exact popDrop (by omega) (by omega) p (fun z b r => (duoBefore (by omega) (by omega)).trans
      (and_congr_right (fun _ => and_iff_left (by omega))))
  rcases g with ⟨g,m⟩|⟨g,w,m⟩
  · have t' := f.twin s (i:=i) (j:=j) (m:=1) (by omega) (by omega) (by omega) (by omega)
      (.inl ⟨g,rfl,m⟩)
    apply anchor s ll hl hh (x:=2) (r:=2) (t:=t)
    refine ⟨⟨t'.1,by omega,by omega,by omega,by omega,by omega,by omega,
      fun p => by have := (duoBefore (by omega) (by omega)).mp p; omega,?_,?_⟩,
      by omega,by omega,by omega,last,h,o,by split at count <;> split at r <;> omega⟩
    · intro y l u o; rw [show y=a by omega]; exact iff_of_true t'.2.1 t'.2.2.1
    intro y l; constructor
    · intro d; have := t'.2.2.2.2.2 _ d l; omega
    intro w; have v : y=2*a ∨ y=2*a+1 := by omega
    rcases v with rfl|rfl
    · exact t'.2.2.2.1
    exact t'.2.2.2.2.1
  have t' := f.twin s (i:=i) (j:=j) (m:=2) (by omega) (by omega) (by omega) (by omega)
    (.inr ⟨g,w,rfl,m⟩)
  rw [ite_eq_left w] at count
  have b2 : Q (a+2) := (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.b2
  by_cases y : t=c-3
  · subst t
    rw [ite_eq_left rfl] at r
    have t : i=2*a-2 ∧ P (a+(c-3)) := by
      rcases u with u|u
      · have n : H a c Q 2=H a c P 2 :=
          popEq (fun z b r => duoSame (by omega) (by omega) (by omega) (by omega))
        omega
      exact u
    exact Anchor.pen s ll hl hh sl ⟨t',by omega,b2,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr t.2,last,h,o,by omega,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
        ((f.high _ (by omega) (by omega)).mpr (by omega)),by omega⟩
  rw [ite_eq_right y] at r
  exact sl.two (P:=Q) t' (by omega) b2 last (by omega) (by omega) k' o h
end
end NearPass.Anchor.Gap
