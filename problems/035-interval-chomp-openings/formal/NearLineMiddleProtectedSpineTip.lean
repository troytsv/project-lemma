import NearLineMiddleProtectedSpineDuo
namespace NearPass.SpineBand
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem tailE (s : Size a c) (pl : ProtectedLaw a c) (u : Tail a c h r P)
    (e : (x=2*a+(h-1) ∧ i=c-1) ∨ (x=2*a+k a c+r ∧ i=h-1)) :
    ¬Loss a c off (cut a c P x) := by
  have := s.width;have := s.offset;have := u.limits s
  have eq : k a c=a+1-c := rfl
  have p := (u.row i (by omega)).mpr (by omega)
  let Q := duo a c P x (a+i)
  have row : ∀ z, a≤z → z<2*a → (Q z ↔ z≠a+h ∧ z≠2*a-1 ∧ z≠a+i) := by
    intro z l v;unfold Q;rw [duoBefore (by omega) (by omega),u.rowB s l v];omega
  have bd : ∀ z, Q z → z<2*a+(h-1) := by
    intro z j;have := u.roof _ j.1.1;have t := j.1.2; have d := j.2;unfold D at d t;omega
  have same : ∀ z, 2*a≤z → z<2*a+(h-1) → (Q z ↔ P z) :=
    fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)
  have g : pairs Q (2*a) (2*a+(h-1)) := by
    intro z l v t;rw [same z l v,same (z+1) (by omega) (by omega)]
    by_cases d : z=2*a
    · subst z;exact iff_of_true u.c0 u.c1
    exact u.aligned z (by omega) v (by omega)
  let T' : Board := fun z=>¬Q (2*a+z)
  have m : pop T' 0 h≠0 := by
    intro w;exact popVoid w (Nat.zero_le (h-1)) (by omega)
      (show T' (h-1) from fun j=>by have := bd _ j;omega)
  obtain ⟨b,l,v,j,d⟩ := popMin m
  have before : ∀ i, i<b → Q (2*a+i) := fun _ a=>Classical.byContradiction (d _ (by omega) a)
  have pos : 0<b := Nat.pos_of_ne_zero fun e=>by subst b;exact j ((same _ (by omega) (by omega)).mpr u.c0)
  have even : b%2=0 := by
    by_cases e : b%2=0
    · exact e
    have y := (g (2*a+(b-1)) (by omega) (by omega) (by omega)).mp (before _ (by omega))
    rw [show 2*a+(b-1)+1=2*a+b by omega] at y
    exact False.elim (j y)
  refine done (survives p (by omega) (by omega))
    (pl.even (P:=Q) (duoFrame u.toFrame (by omega) (by omega)) (fun z p=>by have := bd _ p;omega)
      pos (by omega) even before j ?_ ?_ (fun t=>False.elim (((row _ (by omega) (by omega)).mp t).2.1 rfl)) ?_)
  · unfold T;rw [Gap.add _ (j:=2*a+(h-1)) (by omega) (by omega),
      pop0 (l:=2*a+(h-1)) (by intro z l _ p;have := bd _ p;omega),Nat.add_zero];exact g.even (by omega)
  · have w : above a Q+1=above a P := by
      unfold above Q duo;rw [dPop (by omega) (by omega) (by omega)
        (survives p (by omega) (by omega)), cPop (by omega) (by omega)]
    have := u.oddB s;omega
  refine ⟨fun x=>x-1,?_⟩
  intro y l d p o;dsimp only;have := (row _ (by omega) (by omega)).mp p
  exact ⟨by omega,by omega,by omega,(row _ (by omega) (by omega)).mpr (by omega),by intros;omega⟩

#print axioms tailE
end
end NearPass.SpineBand
