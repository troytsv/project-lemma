import NearLineMiddleFringeNickCore
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Stop.loss (s : Size a c) (u : Stop a c P) : Loss a c off P :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have last:=u.hi (2*a-1) (by omega) (by omega)
  have e:T a P (c-2)%2=0:=by
    unfold T;rw [NearRim.popAdd _ (j:=2*a+2) (by omega) (by omega),
      popfull (by intro z b d;rw [u.row _ b];omega),
      pop0 (l:=2*a+2) (by intro z b d;rw [u.row _ (by omega)];omega)]
    omega
  have free : AFree a c P :=by
    apply LowC.aQuiet s (lowLaw s) (Table.highRule s) u.toFrame (u.pre _ (by omega) (by omega))
    intro i v j q
    by_cases b:i=c-2
    · subst i;exact .inr e
    have :=LowC.oneAt (u.hi (2*a-2) (by omega) (by omega)) (l:=a+k a c+i) (r:=2*a)
      (by omega) (by omega) (by omega) (by omega) j q;omega
  have zc:=(u.row (2*a) (by omega)).mpr (by omega)
  apply Anchor.solve (fun Q=>Q=P) _ rfl
  intro Q eq;subst Q
  refine ⟨fun z p=>by by_cases h:2*a≤z;have :=(u.row z h).mp p;omega;omega,free,?_⟩
  intro z b p
  apply Or.inl
  by_cases g:2*a≤z
  · have :=(u.row _ g).mp p
    by_cases t:z=3*a+1
    · subst z;have h:=(u.twin s (i:=3) (by omega) (by omega) u.three).2;exact done h.1 h.2
    by_cases t:z=2*a
    · subst z
      have h:=(nickNear s u.toFrame (by intro w q;by_cases d:2*a≤w;have :=(u.row _ d).mp q;omega;omega)
        (u.pre _ (by omega) (by omega)) zc u.odd (i:=1) (by omega) (by omega)
        (u.pre _ (by omega) (by omega)) (by unfold T;rw [popfull (by intro z b d;rw [u.row _ b];omega)];omega)).2
      exact done h.1 h.2
    exact nickPos s u.toFrame zc last u.n e (by omega) (by omega) p
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le b
  by_cases v:i=0
  · subst i;exact nickFirst s u.toFrame u.pre u.hi
  by_cases v:i=1
  · subst i;have h:=(u.upper s (i:=a-1) (by omega) (by omega)
      (u.hi _ (by omega) (by omega))).1
    exact done h.1 h.2
  by_cases t:i<c-2
  · have h:=(u.twin s (i:=i) (by by_cases k:i=2;subst i;exact False.elim (u.gap p);omega) t p).1
    exact done h.1 h.2
  have h:=(u.upper s (by omega) (by omega) p).2
  exact done h.1 h.2

#print axioms Stop.loss

end
end NearPass.Index
