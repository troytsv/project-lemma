import NearLineMiddleSwitchCanTurn
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor Two
variable {R : Board} {p u e : Nat}
set_option maxHeartbeats 1800000
theorem railLaw (s : Size a c) (sw : Hinge.GuardedLaw a c)
    (f : CanRail a c l h P) : Loss a c off P := by
  have ev : CalmLaw a c :=calmLaw s sw
  refine Anchor.solve (fun P=>∃ h,CanRail a c l h P) ?_ ⟨h,f⟩
  rintro P ⟨h,u⟩
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have :=u.near;have :=u.top;have :=u.even
  refine ⟨fun _ h=>by have :=u.limit _ h;omega,u.free s,?_⟩
  intro z j p
  by_cases v:z<2*a
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le j
    exact .inl (u.allB s sw (by omega))
  by_cases e:z=3*a-1
  · subst z
    have y:=(u.highPair s ev ((u.upper _ (Nat.le_refl _)).mpr (by omega)) (Nat.le_refl _)).2
    exact .inl (done y.1 y.2)
  by_cases t:z<3*a
  · by_cases v:won a c (cut a c P z)
    · exact .inl v
    have : z≠3*a-2:=fun w=>u.gap (w ▸ p)
    obtain ⟨n,b,_⟩:=u.noHighC s p (by omega) (by omega) v
    by_cases m : z=3*a-5 ∨ z=3*a-3
    · have w : P (3*a-5) :=m.elim (fun e=>e ▸ p) (fun e=>u.special.mpr (e ▸ p))
      have q:= u.special.mp w
      exact Anchor.again w q (by omega) (by omega) (by omega) m ⟨_,u.turn s w q⟩
    have : z≠3*a-4 :=fun w=>u.stop (w ▸ p)
    have blk : pairs P (2*a+k a c+(l+1)) (3*a-5) := by
      intro x j v e
      by_cases w:x<2*a+k a c+h
      · exact iff_of_true (u.head _ (by omega) w) (u.head _ (by omega) (by omega))
      exact u.rest _ (by omega) v (by omega)
    obtain ⟨i,d,r,o,q,w,g⟩:=blk.mate p (by omega) (by omega) (by omega)
    exact Anchor.again q w (by omega) (by omega) (by omega) g ⟨_,u.returnC s (by omega) r q w (by omega)⟩
  have m:=u.limit _ p
  by_cases g:3*a+k a c+l≤z
  · have y:=(u.highPair s ev p g).1;exact .inl (done y.1 y.2)
  obtain ⟨i,b,r,o,w,v,d⟩:=u.strip.mate p (by omega) (by omega) (by omega)
  exact Anchor.again w v (by omega) (by omega) (by omega) d ⟨_,u.lowPair s b r w v o⟩

#print axioms railLaw
end
end NearPass.Index
