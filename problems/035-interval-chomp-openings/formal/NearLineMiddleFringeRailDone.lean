import NearLineMiddleFringeRailHigh
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Still.reply (s : Size a c) (u : Still a c r P) (b:a≤x) (p:P x) :
    Hall.Answer a c (RailForm a c) (cut a c P x) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top;have :=u.even
  by_cases g:3*a≤x
  · have :=u.roof _ p
    have n:x≠3*a:=fun e=>u.d0 (e ▸ p)
    have t:x≠3*a+(r-1):=fun e=>u.edge (e ▸ p)
    obtain ⟨j,f,v,o,q,y,m⟩:=u.block.mate p (by omega) (by omega) (by omega)
    exact again q y (by omega) (by omega) (by omega) m (.inl ⟨_,u.drop s f v o⟩)
  by_cases d:2*a≤x
  · have :=u.count
    refine .inl (LowC.nearPair s (common s).hall u.toFrame ?_ (by omega)
      (by rw [u.ct s (by omega)];omega) d (by omega) p (u.col s (i:=0) (by omega)))
    intro z t;have :=u.roof _ t
    by_cases m:2*a≤z ∧ z<3*a
    · have :=(u.row _ m.1 m.2).mp t;omega
    omega
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le b
  exact u.attack s (by omega) p

theorem Tilt.reply (s : Size a c) (u : Tilt a c h r P) (b:a≤x) (p:P x) :
    Hall.Answer a c (RailForm a c) (cut a c P x) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top;have :=u.low;have :=u.upper;have :=u.odd;have :=u.mode;have :=u.rh
  by_cases g:3*a≤x
  · have :=u.roof _ p
    have n:x≠3*a:=fun e=>u.d0 (e ▸ p)
    by_cases y:x=3*a+(h-2)
    · exact u.special s (by omega) (.inr y)
    have t:x≠3*a+(h-1):=by
      intro e;exact (u.edge (by omega)).2 (e ▸ p)
    obtain ⟨j,f,v,o,q,y,m⟩:=u.block.mate p (by omega) (by omega) (by omega)
    exact again q y (by omega) (by omega) (by omega) m (.inr ⟨h,r,u.drop s f v o⟩)
  by_cases d:2*a≤x
  · apply Or.inl
    have :=(u.row _ d (by omega)).mp p
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le d
    by_cases z:i=0
    · subst i
      have q:=(u.side s (i:=2*(c-1)+1) (by omega) (by omega) (u.high _ (by omega) (by omega))).2
      exact done q.1 q.2
    by_cases w:i%2=0
    · exact u.evenC s (by omega) (by omega) w
    exact u.oddC s (by omega) (by omega) (by omega)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le b
  by_cases j:i<c-2
  · exact u.lowMoves s j p
  have q:=(u.side s (by omega) (by omega) p).1
  exact .inl (done q.1 q.2)

theorem railLoss (s : Size a c) (u : RailForm a c P) : Loss a c off P :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  apply Anchor.solve (RailForm a c) _ u
  rintro Q (⟨r,f⟩|⟨h,r,f⟩)
  · exact ⟨fun _ q=>by have :=f.top;have :=f.roof _ q;omega,f.free s,
      fun z l p=>f.reply s l p⟩
  exact ⟨fun _ q=>by have :=f.top;have :=f.roof _ q;omega,f.free s,
      fun z l p=>f.reply s l p⟩

#print axioms railLoss

end
end NearPass.Index
