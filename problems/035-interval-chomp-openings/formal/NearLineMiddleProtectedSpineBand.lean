import NearLineMiddleProtectedSpineNear
namespace NearPass.SpineBand
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem cPairW (s : Size a c) (pl : ProtectedLaw a c) (u : Long a c P)
    (v : 2*(c-1)≤i) (h : i≤a-3) :
    pair a c P (a+(c-2)) (a+i) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  let Q := duo a c P (a+(c-2)) (a+i)
  have p := u.prefixB (c-2) (by omega)
  have q := u.prefixB i (by omega)
  have bound : ∀ z, Q z → z<2*a+(c-3) := by
    intro z r;have := u.roof z r.1.1;have x := r.1.2;have y := r.2
    have ne : z≠2*a+(c-3) := fun e=>u.gap (e ▸ r.1.1)
    unfold D at x y;omega
  have same : ∀ z, a≤z → z<2*a+(c-3) → z≠a+(c-2) → z≠a+i → Q z :=
    fun _ l r x y=>(duoSame (by omega) (by omega) x y).mpr (u.basic s l r)
  refine both p q (by omega) (by omega) (by omega)
    (pl.odd (P:=Q) (r:=c-3) (duoFrame u.toFrame (by omega) (by omega))
      (fun z p=>by have := bound z p;omega) (by omega) (by omega) (by omega)
      (fun z l=>same _ (by omega) (by omega) (by omega) (by omega)) (fun p=>u.gap p.1.1)
      ?_ ?_ ?_ (same _ (by omega) (by omega) (by omega) (by omega))
      (same _ (by omega) (by omega) (by omega) (by omega)) (by intros;omega))
  · unfold T;rw [Gap.add _ (j:=2*a+(c-3)) (by omega) (by omega),
      pop0 (l:=2*a+(c-3)) (by intro z l _ p;have := bound _ p;omega),
      popfull (by intro z l r;exact same _ (by omega) r (by omega) (by omega))];omega
  · have := duoCount (a:=a) (l:=a) (r:=2*a) p q (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) c
    have := u.topB s;unfold above at *;unfold Q;omega
  unfold U;rw [popfull (by intro z l r;exact same _ l (by omega) (by omega) (by omega))];omega

theorem cPairFirst (s : Size a c) (pl : Anchor.Spine.Law a c) (u : Long a c P)
    (l : c-2<i) (h : i<2*(c-1)) (o : i%2=1) :
    pair a c P (a+(c-2)) (a+i) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have eq : k a c=a+1-c := rfl
  let Q := duo a c P (a+(c-2)) (a+i)
  have row : ∀ j, j<a → (Q (a+j) ↔ j≠c-2 ∧ j≠i) := by
    intro j h;unfold Q;rw [duoBefore (by omega) (by omega),iff_true_intro (u.prefixB j h),true_and];omega
  have roof : ∀ z, Q z → z<3*a+(c-4) := fun _ p=>u.roof _ p.1.1
  have low : ∀ j, j<a → (Q (2*a+j) ↔ j<c-3) := by
    intro j h;unfold Q;rw [duoEq];constructor
    · rintro ⟨p,m,n⟩;have e : j≠c-3 := fun x=>u.gap (x ▸ p);unfold D at *;omega
    intro h;exact ⟨u.prefixC _ h,by unfold D;omega,by unfold D;omega⟩
  have strip : pairs Q (3*a) (3*a+(c-4)) := by
    have same : ∀ z, 3*a≤z → z<3*a+(c-4) → (Q z ↔ P z ∧ 3*a+i-(c-1)≤z) := by
      intro z l h;unfold Q;rw [duoEq];apply and_congr_right;intro _;unfold D;omega
    intro z l h k;rw [same _ l h,same _ (by omega) (by omega),u.strip _ l h k]
    exact and_congr_right (fun _=>by omega)
  refine both (u.prefixB (c-2) (by omega)) (u.prefixB i (by omega)) (by omega) (by omega) (by omega)
    (pl.first (P:=Q) (h:=c-3) ⟨duoFrame u.toFrame (by omega) (by omega),
      by omega,by omega,by omega,.inr ⟨c-2,i,by omega,l,h,fun j _ v=>row _ v⟩,
      fun j h=>(row _ (by omega)).mpr (by omega),fun j h=>low j (by omega),?_,?_,
      fun z p=>by have := roof _ p;omega,by intro z l h;omega,?_⟩)
  · intro j h p;rw [Nat.add_assoc,(low _ (by omega))] at p;omega
  · unfold Anchor.far;rw [pop0 (by
      intro z l h p;obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a≤z)
      have := (low j (by omega)).mp p;omega)]
  refine ⟨3*a+(c-4),by omega,by omega,by omega,strip,fun p=>by have := roof _ p;omega,?_⟩
  intro z l h;omega

#print axioms cPairW
#print axioms cPairFirst
end
end NearPass.SpineBand
