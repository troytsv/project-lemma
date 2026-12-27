import NearLineFansDeep
import NearLineMiddleHighABandSpec
namespace NearPass.Fans
open Interval NearRim
noncomputable section
variable {a c n m t x y i j l r z b h p k' u v w : Nat} {P Q : Board}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open Band
namespace Line

theorem middle (h : Line a c n P) (s : Size a c) (mid : MiddleLaw a c)
    (l : c-2≤j) (u : j<2*c-3) (e : j%2=0)
    (g : j=c-2 → ¬P (3*a-1) ∧ ¬P (3*a))
    (k : 0<t) (v : t<c-2) (r : j≤t+(c-1)) :
    pair a c P (a+j) (3*a+t) := by
  have :=s.width;have :=s.offset;have :=s.even
  let Q:=duo a c P (a+j) (3*a+t)
  have w : ∀ z,3*a≤z → z<3*a+j →
      (Q z ↔ P z ∧ 3*a+(j-(c-1))≤z ∧ z≠3*a+t) := by
    intro z d b;unfold Q;rw [duoEq]
    exact and_congr_right (fun _=>by unfold D;omega)
  have span : ∀ z,Q z → z<2*a+j ∨ 3*a+(j-(c-1))≤z ∧ z<3*a+j := by
    intro z p
    have d:=p.1.2;unfold D at d
    have b : j=c-2 → z≠3*a-1 := fun a h=> (g a).1 (h ▸ p.1.1)
    omega
  have rows : ∀ z,2*a≤z → z<2*a+j → Q z := fun z d b=>
    ⟨⟨h.before s d (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  apply mate
  · exact ⟨h.fourth _ (by omega) (by omega) (by omega) (by omega),by unfold D;omega⟩
  · exact ⟨h.row _ (by omega) (by omega),by unfold D;omega⟩
  apply mid (P:=Q) (duoFrame h.toFrame (by omega) (by omega)) l (by unfold NearPass.k;omega)
  · intro i a'
    unfold Q
    rw [duoBefore (by omega) (by omega),and_iff_right (h.row _ (by omega) (by omega))]
    omega
  · exact fun i d=>rows _ (by omega) (by omega)
  · exact span
  · unfold T
    rw [Gap.add _ (j:=2*a+j) (by omega) (by omega),popfull rows,
      pop0 (l:=2*a+j) (by intro z i j p;have := span z p;omega)]
    omega
  · let b:=max (j-(c-1)) 1
    have hb : b=max (j-(c-1)) 1:=rfl
    have d := cutCount (P:=Q) (l:=3*a+b) (r:=3*a+(c-2)) (x:=3*a+t)
      (by omega) (by omega) (by
        intro z i z'
        rw [w _ (by omega) (by omega),and_iff_right
          (h.fourth _ (by omega) (by omega) (by omega) (by omega))]
        omega)
    rw [Gap.add _ (j:=3*a+b) (by omega) (by omega),pop0 (l:=3*a)]
    · omega
    intro z i z' p
    have := span z p
    exact (g (by omega)).2 ((show z=3*a by omega) ▸ p.1.1)
  by_cases d:j=c-2
  · rw [pop0 (by intro z i j;omega)]
  by_cases f:P (3*a+(c-2))
  · rw [popfull]
    · omega
    intro z b c'
    rw [w _ (by omega) c']
    refine ⟨?_,by omega,by omega⟩
    by_cases q:z=3*a+(c-2)
    · exact q.symm ▸ f
    by_cases q':z=3*a+(c-1)
    · exact q'.symm ▸ h.lock.mp f
    exact h.fourth _ (by omega) (by omega) q q'
  rw [Gap.add _ (j:=3*a+c) (by omega) (by omega),pop0 (r:=3*a+c),popfull (l:=3*a+c)]
  · omega
  · intro z b c'
    rw [w _ (by omega) c']
    exact ⟨h.fourth _ (by omega) (by omega) (by omega) (by omega),by omega,by omega⟩
  intro z b c' p
  by_cases q:z=3*a+(c-2)
  · exact f (q ▸ p.1.1)
  exact f (h.lock.mpr ((show z=3*a+(c-1) by omega) ▸ p.1.1))

theorem lowD (h : Line a c n P) (s : Size a c) (mid : MiddleLaw a c)
    (l : 0<t) (r : t<c-2) : ¬goodAt a c off P (3*a+t) := by
  have :=s.width;have :=s.offset;have :=s.even
  exact stop (h.middle s mid (j:=c) (by omega) (by omega) s.even (by intro;omega) l r (by omega)).2

end Line

end
end NearPass.Fans
