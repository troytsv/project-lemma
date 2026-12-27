import ZeroPassTideAll
namespace Screen.DuoPass.FifthHigh.Tide
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

private theorem except4 {l r d e f g : Nat} (x:l≤d) (y:d<r) (p:l≤e) (q:e<r) (u:l≤f)
    (v:f<r) (w:l≤g) (t:g<r) (side:d≠e ∧ d≠f ∧ d≠g ∧ e≠f ∧ e≠g ∧ f≠g)
    (h:∀ z,l≤z→z<r→(P z ↔ z≠d ∧ z≠e ∧ z≠f ∧ z≠g)) : pop P l r + 4=r-l := by
  have h₁:=popDrop (P:=fun _=>True) (Q:=fun z=>z≠d) x y trivial (by intros;rw [true_and])
  have h₂:=popDrop (P:=fun z=>z≠d) (Q:=fun z=>z≠d ∧ z≠e) p q (by omega) (by intros;rfl)
  have h₃:=popDrop (P:=fun z=>z≠d ∧ z≠e) (Q:=fun z=>z≠d ∧ z≠e ∧ z≠f) u v
    (by omega) (by intro z _ _;omega)
  have h₄:=popDrop (P:=fun z=>z≠d ∧ z≠e ∧ z≠f) (Q:=P) w t (by omega)
    (by intro z a b;rw [h z a b];omega)
  rw [popfull (P:=fun _=>True) (by intros;trivial)] at h₁
  omega

theorem debt (s:Bounds a c k m) (guard:Film.High.NestLaw a c k m)
    (b:i=m-1 ∨ i=m-2) (f:Room a c (4*a-1) P)
    (top:∀ z,4*a-1≤z → (P z ↔ z<5*a-1 ∧ z≠4*a-1 ∧ z≠4*a+2 ∧ z≠4*a+i ∧ z≠4*a+k+3))
    (x:Nat) (h:P x) (l:4*a+(m-3)≤x) (u:x≤4*a+k+1) : Answer a c P (4*a-3) x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e

  have :=s.odd
  have n:=(top x (by omega)).mp h
  let R:=duo a c P (4*a-3) x
  have q:=f.haveAt (4*a-3) (by omega) (by omega)
  have high (z) (l:4*a<z) : R z ↔ z<4*a+k+(m-2) ∧ z≠4*a+2 ∧ z≠4*a+i ∧ z≠x ∧ z≠4*a+k+3 := by
    unfold R;rw [duo_eq,top _ (by omega)];unfold Gone D;omega
  have cap (z) (r:R z) : z<4*a+k+(m-2):=by
    by_cases w:4*a<z
    · exact ((high z w).mp r).1
    omega
  have zero (j) (u:4*a+k+(m-2)≤j) : pop R j (5*a)=0 :=
    pop0 (by intro z l t h;have :=cap _ h;omega)
  refine ⟨q,⟨h,by unfold D;omega⟩,Pool.loss (P:=R) s
    ⟨kept s.toSize ⟨f.toReady,fun z b d=>f.haveAt _ b (by omega)⟩ (by omega) (by omega),?_,
      cap,by rw [high _ (by omega)];omega,by rw [high _ (by omega)];omega,?_,?_,?_⟩ guard⟩
  · intro z t;unfold R;rw [duo_eq];unfold Gone D
    by_cases r:3*a+z<4*a-1
    · rw [and_iff_right (f.haveAt _ (by omega) r)];omega
    rw [top _ (by omega)];omega
  · rw [Rim.popAdd _ (j:=4*a+k+(m-2)) (by omega) (by omega),zero _ (by omega)]
    have v:=except4 (P:=R) (l:=4*a+1) (r:=4*a+k+(m-2)) (d:=4*a+2) (e:=4*a+i)
      (f:=x) (g:=4*a+k+3) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by intro z l u;rw [high _ (by omega)];omega)
    omega
  · intro j a₁ b e
    have d:=popDrop (P:=fun _=>True) (Q:=R) (by omega:4*a+1≤4*a+2) (by omega:4*a+2<4*a+j)
      trivial (by intro z l u;rw [high _ (by omega),true_and];omega)
    rw [popfull (P:=fun _=>True) (by intros;trivial)] at d;omega
  intro j t d
  rw [Rim.popAdd _ (j:=4*a+k+(m-2)) (by omega) (by omega),zero _ (by omega)]
  by_cases j2:j=2
  · subst j
    rw [Rim.popAdd _ (j:=4*a+k+3+1) (by omega) (by omega),pop0 (by
      intro z l u;rw [high _ (by omega)];omega),popfull (by intro z l u;rw [high _ (by omega)];omega)]
    omega
  rw [popfull (by intro z b d;rw [high _ (by omega)];omega)]
  omega

#print axioms debt
end
end Screen.DuoPass.FifthHigh.Tide
