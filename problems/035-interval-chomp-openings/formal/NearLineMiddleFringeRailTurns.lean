import NearLineMiddleFringeRailPairs
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Still.trim (s : Size a c) (u : Still a c r P) (b:2≤t) (v:t+1<r) (o:t%2=0)
    (g:¬P (3*a+t)) : Still a c t (duo a c P (a+t) (a+t+1)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top;have :=u.even
  refine ⟨u.toRail.near s (by omega) v (by omega),o,
    u.aligned.drop (by omega) (fun _ _ _=>duoBefore (by omega) (by omega)) (by omega),?_,?_⟩
  · refine (u.block.sub (Nat.le_refl _) (by omega) rfl).byEq (by omega) ?_
    intro z j d;rw [duoEq];unfold D;exact and_iff_left (by omega)
  intro p
  apply g
  rw [show 3*a+t=3*a+(t-1)+1 by omega]
  exact (u.block _ (by omega) (by omega) (by omega)).mp p.1.1

theorem Still.turn (s : Size a c) (u : Still a c r P) (b:3≤t) (v:t<r) (o:t%2=1)
    (g:P (3*a+(t-1))) : Tilt a c t t (duo a c P (a+t) (3*a+(t-1))) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top;have :=u.even
  have m:=u.toRail.back s (by omega) v (by omega) g
  refine ⟨m,b,by omega,o,o,.inl rfl,?_,m.front _ (by omega) (by omega),m.gap,
    (u.aligned.sub (by omega) (Nat.le_refl _) (by omega)).byEq (by omega)
      (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)),?_,?_⟩
  · intro z i j e;exact iff_of_true (m.front _ (by omega) j) (m.front _ (by omega) (by omega))
  · refine (u.block.sub (Nat.le_refl _) (by omega) rfl).byEq (by omega) ?_
    intro z j d;rw [duoEq];unfold D;exact and_iff_left (by omega)
  intro _
  refine ⟨?_,fun p=>p.2 (.inl rfl)⟩
  rw [duoEq];unfold D
  refine ⟨(u.block _ (by omega) (by omega) (by omega)).mpr ?_,by omega⟩
  rw [show 3*a+(t-2)+1=3*a+(t-1) by omega];exact g

theorem Tilt.turn (s : Size a c) (u : Tilt a c h r P) (e:r=h) :
    Still a c (h-1) (duo a c P (a+(h-1)) (3*a+(h-2))) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top;have :=u.low;have :=u.upper;have :=u.odd;have :=u.mode;have :=u.rh
  rw [show h-2=h-1-1 by omega]
  have m:=u.toRail.back s (t:=h-1) (by omega) (by omega) (by omega) (u.edge e).1
  refine ⟨m,by omega,?_,?_,fun p=>p.2 (.inl rfl)⟩
  · intro z b v o
    by_cases j:z<a+(h-1)
    · exact iff_of_true (m.front _ b j) (m.front _ (by omega) (by omega))
    by_cases i:z=a+(h-1)
    · rw [i,show a+(h-1)+1=a+h by omega]
      exact iff_of_false m.gap (fun p=>u.stop p.1.1)
    rw [duoSame (by omega) (by omega) (by omega) (by omega),
      duoSame (by omega) (by omega) (by omega) (by omega)]
    exact u.aligned _ (by omega) v (by omega)
  refine (u.block.sub (Nat.le_refl _) (by omega) rfl).byEq (by omega) ?_
  intro z j d;rw [duoEq];unfold D;exact and_iff_left (by omega)

#print axioms Still.turn
#print axioms Tilt.turn

end
end NearPass.Index
