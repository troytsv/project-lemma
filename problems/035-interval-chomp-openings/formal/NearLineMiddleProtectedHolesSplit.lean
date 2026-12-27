import NearLineMiddleProtectedHolesBase
namespace NearPass.Band.Holes
open Interval NearRim Hall
noncomputable section
variable {a c i j t b l m r x y z d w v h : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem splitLow (s : Size a c) (u : Shape a c d P) (l : 2≤i) (h : i+1<c-2) (o : i%2=0) :
    Shape a c d (duo a c P (a+i) (a+i+1)) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd;have := u.mode
  have ek : k a c=a+1-c := rfl
  let Q := duo a c P (a+i) (a+i+1)
  have eq : ∀ z, 2*a≤z → z<3*a → (Q z ↔ P z ∧ (z<2*a+i ∨ 2*a+k a c+(i+1)≤z)) := by
    intro z l r;unfold Q;rw [duoEq];apply and_congr_right;intro _;unfold D;omega
  have no : ∀ z, 2*a+i≤z → z<2*a+k a c+3 → ¬Q z := by
    intro z d v p;have := ((eq _ (by omega) (by omega)).mp p).2;omega
  unfold Q at eq
  refine ⟨duoFrame u.toFrame (by omega) (by omega),u.mode,fun _ p=>u.bound _ p.1.1,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.b0,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.b1,
    u.low.drop (i:=a+i) (by omega) ?_ (by omega),?_,?_,fun p=>u.c1 p.1.1,
    u.first.restrict (i:=2*a+i) (by omega) ?_ (by omega),
    by rw [pop0 (fun z l v=>no z (by omega) (by omega))],
    iff_of_false (no _ (by omega) (by omega)) (no _ (by omega) (by omega)),
    fun _=>no _ (by omega) (by omega),fun _ p=>False.elim (no _ (by omega) (by omega) p),?_⟩
  · intro z l r;exact duoBefore (by omega) (by omega)
  · intro z l r;exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.high _ l r)
  · exact (eq _ (by omega) (by omega)).mpr ⟨u.c0,by omega⟩
  · intro z l r; rw [eq _ (by omega) (by omega)];exact and_congr_right (fun _=>by omega)
  · intro z l r t;rw [eq _ (by omega) (by omega),eq _ (by omega) (by omega),u.tail _ l r t]
    exact and_congr_right (fun _=>by omega)

theorem lowB (s : Size a c) (ll : LowLaw a c) (u : Shape a c d P)
    (v : i<c-2) (p : P (a+i)) : Answer a c (Shape a c d) (cut a c P (a+i)) := by
  have := s.width;have := s.offset;have := s.even
  let Q := cut a c P (a+i)
  have low : U a Q (c-2)%2=1 := by
    have := u.lowEven s
    have m : U a Q (c-2)+1=U a P (c-2) := dPop (by omega) (by omega) (by omega) p
    omega
  have last : Q (2*a-1) := survives (u.high _ (by omega) (by omega)) (by omega) (by omega)
  have g : T a Q (c-2)=T a P i := by
    unfold T;rw [Gap.add _ (j:=2*a+i) (by omega) (by omega),
      pop0 (l:=2*a+i) (by intro z l h r;have := r.2;unfold D at this;omega),Nat.add_zero]
    unfold Q;exact cPop (by omega) (by omega)
  by_cases z : i=0
  · subst i
    have m : MinB a Q 1 := ⟨survives u.b1 (by omega) (by omega),
      fun _ h p=>p.2 (.inl (by omega))⟩
    have := Guarded.lastH s last
    refine .inl fun h=>(recursion.mp h).2 ⟨c-2,(ll Q (u.toFrame.keep (by omega)) _ (by omega)).mpr
      ⟨low,by omega,.inl ⟨?_,1,by omega,m,rfl⟩⟩⟩
    rw [g];exact pop0 (by intro z l r;omega)
  by_cases j : T a P i%2=1
  · exact .inl fun h=>(recursion.mp h).2 ⟨c-2,Guarded.winP s ll (u.toFrame.keep (by omega)) last low
      (by rw [g];exact j) (survives u.c0 (by omega) (by omega))⟩
  have e : i%2=1 := by
    by_cases t : i%2=1
    · exact t
    exact False.elim (j (u.early s (by omega) (by omega) (by omega)))
  have two : 2<i := by
    by_cases t : i=1
    · subst i;exact False.elim (j (by unfold T;rw [popSingle (by omega) (by omega) u.c0 (by
        intro z l t p;omega)]))
    omega
  have w : P (a+(i-1)) := by
    rw [u.low _ (by omega) (by omega) (by omega),show a+(i-1)+1=a+i by omega]
    exact p
  refine .inr ⟨_,survives w (by omega) (by omega),?_⟩
  change Shape a c d (duo a c P (a+i) (a+(i-1)))
  rw [swapped,←show a+(i-1)+1=a+i by omega]
  exact splitLow s u (by omega) (by omega) (by omega)

#print axioms lowB
end
end NearPass.Band.Holes
