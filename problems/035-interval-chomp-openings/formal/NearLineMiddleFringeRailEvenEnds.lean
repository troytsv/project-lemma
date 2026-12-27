import NearLineMiddleFringeRailOddGap
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Still.one (s : Size a c) (u : Still a c r P) : won a c (cut a c P (a+1)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top;have :=u.even
  let Q:=duo a c P (a+1) a
  have roof : ∀ z,Q z → z<2*a :=by
    intro z p;have :=p.2;unfold D at this
    by_cases v:z<3*a ∧ 2*a≤z
    · have :=(u.row _ v.2 v.1).mp p.1.1;omega
    omega
  have p:=u.front a (by omega) (by omega)
  have q:=u.front (a+1) (by omega) (by omega)
  have e:above a Q+2=above a P:=duoCount q p (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) c
  have :=u.count
  have n:∀ b,b<c-2 → MinB a Q b → b%2=1 → False:=by
    intro b v h o
    have z:=h.1
    have g:b≠1:=fun t=>z.1.2 (.inl (by omega))
    have j:b≠c-3:=fun t=>u.blank (t ▸ z.1.1)
    apply h.2 (b-1) (by omega)
    refine (duoSame (by omega) (by omega) (by omega) (by omega)).mpr ?_
    apply (u.aligned _ (by omega) (by omega) (by omega)).mpr
    rw [show a+(b-1)+1=a+b by omega]
    exact z.1.1
  apply done (survives p (a:=a) (x:=a+1) (by omega) (by omega))
  have f:Frame a c Q:=duoFrame u.toFrame (by omega) (by omega)
  refine ((common s).hall.pure f roof).mpr ⟨by omega,?_⟩
  apply classify s (lowLaw s) (Table.highRule s) f
  · rintro i b ⟨_,_,⟨_,v,t,m,o⟩|⟨z,_⟩⟩
    · exact n _ (by omega) m o
    have :=roof _ z;omega
  intro i _ h
  obtain ⟨v,t,m,o,_⟩:=h.minOdd
  exact n _ t m o

theorem Still.lastMove (s : Size a c) (u : Still a c r P) : won a c (cut a c P (2*a-1)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top;have :=u.even
  let Q:=duo a c P (2*a-1) (2*a+(r-1))
  have row (z) (b:a≤z) (t:z<2*a-1) : Q z ↔ P z:=duoSame
    (by omega) (by omega) (by omega) (by omega)
  have col (z) (b:2*a≤z) : Q z ↔ z<2*a+(r-1):=by
    unfold Q;rw [duoEq];unfold D
    by_cases t:z<3*a
    · rw [u.row _ b t];omega
    exact iff_of_false (by rintro ⟨p,g⟩;have :=u.roof _ p;omega) (by omega)
  have e:above a Q+1=above a P:=popDrop (by omega) (by omega) (u.last s)
    (fun z b t=>by unfold Q;rw [duoBefore (by omega) (by omega)];exact and_congr_right (fun _=>by omega))
  have :=u.count
  have q:=u.col s (i:=r-1) (by omega)
  apply done (survives q (a:=a) (x:=2*a-1) (by omega) (by omega))
  refine oddEnd s (lowLaw s) (Table.highRule s) (common s).hall (P:=Q) (m:=r-1) (t:=r+1)
    ⟨duoFrame u.toFrame (by omega) (by omega),by omega,by omega,by omega,by omega,by omega,
    fun q=>q.1.2 (.inl rfl), (row _ (by omega) (by omega)).mpr (u.front _ (by omega) (by omega)),
    (row _ (by omega) (by omega)).mpr (u.front _ (by omega) (by omega)),
    (col _ (by omega)).mpr (by omega),?_,?_,?_,?_,?_,.inl (by omega)⟩
  · unfold U;rw [popEq (Q:=P) (fun z b v=>row _ b (by omega)),
      NearRim.popAdd _ (j:=a+r) (by omega) (by omega),popfull u.front,
      pop0 (l:=a+r) (by intro z b t;rw [show z=a+r by omega];exact u.gap)]
    omega
  · unfold H;rw [NearRim.popAdd _ (j:=2*a-1) (by omega) (by omega),
      popfull (fun z b v=>(row _ (by omega) v).mpr (u.high _ (by omega) (by omega))),
      pop0 (l:=2*a-1) (by intro z b t p;exact p.1.2 (.inl (by omega)))];omega
  · intro z b v t;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)]
    exact iff_of_true (u.front _ (by omega) (by omega)) (u.front _ (by omega) (by omega))
  · intro z b v t;rw [col _ (by omega),col _ (by omega)];omega
  intro z p;by_cases g:2*a≤z
  · exact (col _ g).mp p
  omega

end
end NearPass.Index
