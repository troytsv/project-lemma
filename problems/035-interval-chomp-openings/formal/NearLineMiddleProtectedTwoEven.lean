import NearLineMiddleProtectedTwoBlocked
namespace NearPass.Two
open Interval NearRim Hall
noncomputable section
variable {a c i j t b l m r x y z v w d h : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

def Safe (a c : Nat) (P : Board) :=
  ∀ b, First a c P b → b%2=0 → Avoid a c P 1 ∧ ¬Twin a c P b

theorem leftExit (s : Size a c) (_f : Rows a c P) (e : above a P%2=0) (g : Safe a c P)
    (p : L a c P%2=1) (q : F a c P%2=0) : Reach a c P := by
  have := s.width;have := s.offset
  obtain ⟨i,d,m⟩ := leftMax (show L a c P≠0 by omega)
  have := d.1
  let Q := cut a c P (2*a+i)
  have h : L a c Q+1=L a c P := dPop (by unfold k;omega) (by omega) (by omega) d.2
  have y : F a c Q=F a c P := cPop (by omega) (by omega)
  refine ⟨2*a+i,by omega,d.2,.inl ⟨?_,?_,?_⟩⟩
  · unfold above;rw [cPop (by omega) (by omega)];exact e
  · rw [counts s]; unfold Q at *;omega
  intro b j k'
  change First a c Q b at j
  have l : First a c P b := by
    refine ⟨⟨j.mem.1,j.mem.2.1⟩,?_⟩
    intro z w;by_cases v : z=i
    · subst z;exact m _ ⟨j.mem.1,j.mem.2.1⟩
    exact j.least _ ⟨w.1,survives w.2 (by omega) (by have := w.1;unfold k at *;omega)⟩
  refine ⟨?_,fun t=>by have := t.1; unfold Q at *;omega⟩
  intro t b' v r
  by_cases a' : i<t
  · rw [tAll v (by intro z w;have := m z ⟨w.1,w.2.1⟩;omega)] at r;unfold Q at *;omega
  unfold T at r;rw [cPop (by omega) (by omega)] at r
  unfold V;rw [cPop (by omega) (by omega)]
  exact (g b l k').1 t b' v r

theorem rightExit (s : Size a c) (e : above a P%2=0) (g : Safe a c P)
    (p : L a c P%2=0) (q : F a c P%2=1) : Reach a c P := by
  have := s.width;have := s.offset
  obtain ⟨i,d,m⟩ := rightMin s (P:=P) (by omega)
  have := d.1
  let Q := cut a c P (2*a+k a c+i)
  have h : F a c Q+1=F a c P := dPop (by omega) (by omega) (by unfold k;omega) d.2
  have y : L a c Q=L a c P := cPop (by unfold k;omega) (by omega)
  refine ⟨2*a+k a c+i,by omega,d.2,.inl ⟨?_,?_,?_⟩⟩
  · unfold above;rw [cPop (by omega) (by omega)];exact e
  · rw [counts s]; unfold Q at *;omega
  intro b j k'
  have l : First a c P b :=
    ⟨⟨j.mem.1,j.mem.2.1⟩,fun z w=>j.least _ ⟨w.1,survives w.2 (by have := w.1;omega) (by have := w.1;omega)⟩⟩
  refine ⟨?_,fun t=>by have := t.1; unfold Q at *;omega⟩
  intro t b' v r
  by_cases a' : t≤i
  · rw [vAll s (by intro z w;have := m z ⟨w.1,w.2.1⟩;omega)];unfold Q at *;omega
  unfold T at r;rw [cPop (by omega) (by omega)] at r
  unfold V;rw [cPop (by omega) (by omega)]
  exact (g b l k').1 t b' v r

theorem even (s : Size a c) (f : Rows a c P) (e : above a P%2=0)
    (m : ¬Reach a c P) : Valid a c P := by
  have h : Safe a c P := by
    intro b p w
    exact ⟨fun t d v g r=>m (restore s f p (by omega) d v g r),
      fun ⟨l,r,q⟩=>m (singletons s f p q (by omega) (by omega) l r)⟩
  refine .inl ⟨e,?_,h⟩
  rw [counts s]
  by_cases v : L a c P%2=1
  · by_cases d : F a c P%2=0
    · exact False.elim (m (leftExit s f e h v d))
    omega
  by_cases d : F a c P%2=1
  · exact False.elim (m (rightExit s e h (by omega) d))
  omega

#print axioms even
end
end NearPass.Two
