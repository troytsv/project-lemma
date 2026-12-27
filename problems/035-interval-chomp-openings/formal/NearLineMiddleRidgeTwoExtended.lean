import NearLineMiddleRidgeTwoTurn
namespace NearPass.Index.Cliff
open Interval NearRim Band Hall Anchor Anchor.Pen Two
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1600000



theorem Turn.more (s : Size a c) (f : Turn a c t P) (p : P z) (d : 2*a<z) :
    Answer a c (Turn a c t) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.long;have :=f.high;have :=f.even
  have b := f.bound _ p
  by_cases e : z<2*a+t
  · obtain ⟨y,b',v,q,n,t'⟩ := f.toTrail.lowC s p d e
    refine .inr ⟨_,survives q n (by omega),t',f.long,?_,fun p=>f.gone p.1.1,?_⟩
    · change duo a c P z y _ ↔ duo a c P z y _
      rw [duoSame (by omega) (by omega) (by omega) (by omega),
          duoSame (by omega) (by omega) (by omega) (by omega)];exact f.early
    change pop (duo a c P z y) _ _%2=0
    rw [popEq (Q:=P) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))]
    exact f.tail
  obtain ⟨y,u,v,q,n,h⟩:=arrangeHead p (by omega) b (by omega) f.early f.tail
  refine .inr ⟨_,survives q n (by omega),
    f.toTrail.pair s d (by omega) (by omega) (by omega) (.inr (.inr (by omega))),
    f.long,?_,fun p=>f.gone p.1.1,?_⟩
  · change duo a c P z y _ ↔ duo a c P z y _
    rw [duoBefore (by omega) (by omega),duoBefore (by omega) (by omega),f.early,h]
  have m:=duoCount (a:=a) p q n.symm (by omega : 2*a+t≤z) b u v (by omega) c
  have :=f.tail;change pop (duo a c P z y) _ _%2=0;omega

theorem Turn.highMove (s : Size a c) (f : Turn a c t P) : won a c (cut a c P (a+(k a c+t))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.long;have :=f.high;have :=f.even
  by_cases j : P (2*a+k a c+t)
  case neg =>
    have v : Regular a c 1 t P :=
      ⟨f.toTrail,j,by
        have n:=f.tail
        rw [pop,ite_eq_left (show 2*a+t≤2*a+k a c+t by omega),bit0 j] at n;omega,
        fun _ h=>False.elim (f.gone h),by intro e;omega⟩
    exact fun h=>(recursion.mp (regular s (lowLaw s) (Table.highRule s) (Table.double s) (Table.origin s) v)).2
      ⟨_,f.toTrail.get s (by omega) (by omega),h⟩
  by_cases w : WSpan a c t P 1%2=1
  · exact f.toTrail.endOdd s (Table.origin s) w
  by_cases e : ∃ x,0<x ∧ x<t ∧ x%2=0 ∧ WSpan a c t P x%2=0
  · obtain ⟨x,b,u,o,m⟩:=e
    exact f.toTrail.endEven s (lowLaw s) (Table.highRule s) (Table.double s) (Table.origin s)
      (by intro i l v;omega) b u o m
  refine done (survives (f.toTrail.get s (z:=a+(k a c+(t-2))) (by omega) (by omega))
    (by omega) (by omega)) (f.shift s j ?_)
  intro i l v o;have d : WSpan a c t P i%2≠0 :=fun h=>e ⟨i,l,v,o,h⟩;omega

theorem Turn.win (s : Size a c) (g : Turn a c t P) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply Anchor.solve (Turn a c t) _ g
  intro Q f
  have u :=f.toTrail
  refine ⟨fun z p=>by have :=u.roof s _ p;omega,u.free s (lowLaw s) (Table.highRule s),?_⟩
  intro z b p
  by_cases d : 2*a<z
  · exact f.more s p d
  by_cases e : z=2*a
  · subst z;exact .inl (u.noZero s (Table.double s) (fun _=>f.early.mp))
  by_cases i : z=a
  · subst z;exact .inl (u.zero s (lowLaw s))
  have := (u.row z b (by omega)).mp p
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le b
  by_cases v : y≤t
  · exact .inl (u.hit s (lowLaw s) (Table.highRule s) (Table.double s) (Table.origin s) (by omega) v)
  by_cases r : y<k a c+t
  · exact .inl (u.highReply s (lowLaw s) (Table.highRule s) (Table.double s) (Table.origin s) (by omega) r)
  rw [show y=k a c+t by omega]
  exact .inl (f.highMove s)

#print axioms Turn.win
end
end NearPass.Index.Cliff
