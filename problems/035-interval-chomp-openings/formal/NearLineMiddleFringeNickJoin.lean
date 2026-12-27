import NearLineMiddleFringeNickRise
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Nick.loss (s : Size a c) (sw : Hinge.GuardedLaw a c) (lip : LipLaw a c)
    (h : Nick a c l P) : Loss a c off P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  apply Anchor.solve (Nick a c l) _ h
  intro Q u
  have :=u.lo;have :=u.hi;have :=u.odd
  refine ⟨fun z p=>by have :=u.bound _ p;omega,u.free s,?_⟩
  intro z d p
  by_cases e:3*a≤z
  · by_cases g:z=3*a+1
    · subst z;have b:=(u.two s).2;exact .inl (done b.1 b.2)
    have n:z≠3*a:=fun f=>u.none (f ▸ p)
    have :=u.bound _ p
    obtain ⟨j,b,v,o,q,r,m⟩:=u.gap.mate p (by omega) (by omega) (by omega)
    refine Anchor.again q r (by omega) (by omega) (by omega) m
      ⟨duoFrame u.toFrame (by omega) (by omega),u.lo,u.odd,u.hi,?_,?_,
      fun _ p=>u.bound _ p.1.1,fun p=>u.none p.1.1,
      u.gap.drop (by omega) (fun _ _ _=>duoBefore (by omega) (by omega)) o,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.tip⟩
    · intro i g h;rw [duoSame (by omega) (by omega) (by omega) (by omega)];exact u.row i g h
    intro i g h;rw [duoSame (by omega) (by omega) (by omega) (by omega)];exact u.left i g h
  apply Or.inl
  by_cases g:2*a≤z
  · obtain ⟨n,b,t⟩:=u.counts s
    have :=(u.left _ g (by omega)).mp p
    by_cases y:z=2*a
    · subst z
      have w:=(nickNear s u.toFrame
        (by intro j q;by_cases d:2*a≤j ∧ j<3*a
            · have :=(u.left _ d.1 d.2).mp q;omega
            have :=u.bound _ q;omega)
        ((u.row _ (by omega) (by omega)).mpr (by omega)) p b (i:=1) (by omega) (by omega)
        ((u.row _ (by omega) (by omega)).mpr (by omega))
        (by unfold T;rw [popfull (by intro z h d;rw [u.left _ h (by omega)];omega)];omega)).2
      exact done w.1 w.2
    exact nickPos s u.toFrame ((u.left _ (by omega) (by omega)).mpr (by omega))
      ((u.row _ (by omega) (by omega)).mpr (by omega)) n t (by omega) (by omega) p
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le d
  by_cases v:i<c-2
  · exact u.low s v p
  by_cases m:i≤a-2
  · exact u.high s sw lip (by omega) m p
  rw [show a+i=2*a-1 by omega];exact u.last s

theorem notchFromLip (s : Size a c) (sw : Hinge.GuardedLaw a c) (lip : LipLaw a c) :
    NotchLaw a c :=by
  intro l P u
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  refine Nick.loss s sw lip ⟨u.toFrame,u.lo,u.odd,u.hi,u.row,u.left,?_,?_,?_,?_⟩
  · intro z q;by_cases h:3*a≤z
    · exact ((u.high _ h).mp q).2
    omega
  · rw [u.high _ (by omega)];omega
  · intro z b d e;rw [u.high _ (by omega),u.high _ (by omega)];omega
  rw [u.high _ (by omega)];omega

#print axioms notchFromLip

end
end NearPass.Index
