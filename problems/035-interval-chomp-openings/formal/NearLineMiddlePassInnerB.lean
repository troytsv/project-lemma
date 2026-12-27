import NearLineMiddlePassInnerBar
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500



theorem OddC.notch (s : Size a c) (u : OddC a c l h P) :
    Notch a c l (duo a c P (a+(c-1)) (a+(c-3))) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  refine ⟨duoFrame u.toFrame (by omega) (by omega),u.lo,u.odd,u.hi,?_,?_,?_⟩
  · intro z v r;rw [duoBefore (by omega) (by omega),and_iff_right (u.row _ v r)];omega
  · intro z v r;rw [duoEq];unfold D
    by_cases b:z<2*a+k a c
    · rw [u.left _ v b];omega
    omega
  intro z v
  rw [duoEq];unfold D
  exact ⟨fun q=>by have :=u.limit _ q.1;have : z≠3*a :=fun e=>u.empty (e ▸ q.1);omega,
    fun h=>⟨u.lower _ (by omega) h.2,by omega,by omega⟩⟩

theorem InnerC.allB (s : Size a c) (sw : Hinge.GuardedLaw a c)
    (nl : NotchLaw a c) (bl : BarsLaw a c) (u : InnerC a c l P)
    (kind : EvenC a c l P ∨ ∃ h, OddC a c l h P)
    (v : i<a) : won a c (cut a c P (a+i)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  by_cases top : i=a-1
  · rw [show a+i=2*a-1 by omega]
    have g := u.lastB s;exact done g.1 g.2
  by_cases p : i=a-2
  · rw [show a+i=2*a-2 by omega]
    have g:=(u.pen s ((u.left (2*a+(c-3)) (by omega) (by omega)).mpr (by omega))
      (by omega) (by omega) (by intros;omega)).2
    exact done g.1 g.2
  by_cases hi:c-2≤i
  · by_cases m:i=c-1
    · subst i
      rcases kind with f|⟨h,f⟩
      · exact u.highB s sw hi (by omega) (fun _=>f.first)
      exact done (survives (u.row (a+(c-3)) (by omega) (by omega)) (by omega) (by omega))
        (nl (f.notch s))
    exact u.highB s sw hi (by omega) (by omega)
  have n:=u.prefixC s (i:=i) (by omega)
  by_cases h:i=0 ∨ T a P i%2=1
  · have last:=u.row (2*a-1) (by omega) (by omega)
    apply LowC.hitLow s (lowLaw s) u.toFrame (u.small s) (by omega) (Guarded.lastH s last) last (by omega)
      (u.row _ (by omega) (by omega)) (u.row _ (by omega) (by omega))
      ((u.left _ (by omega) (by omega)).mpr (by omega)) (by omega)
  have d:2≤i:=by split at n <;> omega
  by_cases e:F a c (cut a c P (a+i))%2=0
  · rcases kind with f|⟨j,f⟩
    · split at n
      · exact f.past s sw (by omega) (by omega) (by omega) e
      exact f.early s d (by omega) (by omega) e
    split at n
    · exact f.past s bl (by omega) (by omega) (by omega) e
    exact f.early s d (by omega) (by omega) e
  exact u.afterOdd s d (by omega) (by omega) (by omega)


end
end NearPass.Index
