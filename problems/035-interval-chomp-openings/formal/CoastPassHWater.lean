import ZeroPassTiltFinal
namespace Screen.DuoPass.Film.High
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k m n i j r x y z t b u v : Nat} {P Q W R G : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

private theorem spring (s:Bounds a c k m) (f:Room a c (3*a) P) (l:3≤i) (u:i≤m-3)
    (q:∀ z,z≤a→(P (3*a+z) ↔ z≠1 ∧ z≠k+m ∧ z≠k+(m-1) ∧ ¬G z))
    (gl:∀ z,G z → 2≤z ∧ z≤i)
    (cap:∀ z,P z→z≤4*a ∨ 4*a+k+i<z ∧ z<4*a+k+(m-1))
    (o:pop P (4*a+k+i+1) (4*a+k+m)%2=1) :
    Slant.Shape a c k m P ∧ hs a P = 1 + pop G 2 (i+1) + 2 ∧ ys a k P%2=1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have keep (z) (uz:z≤a) (d:z<2 ∨ i<z) :
      P (3*a+z) ↔ z≠1 ∧ z≠k+m ∧ z≠k+(m-1) := by
    rw [q z uz,and_iff_left (show ¬G z from fun p=>by have :=gl z p;omega)]
  refine ⟨⟨f,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [show 3*a=3*a+0 by omega,keep _ (by omega) (by omega)];omega
  · rw [keep _ (by omega) (by omega)];omega
  · intro z d b;rw [keep _ (by omega) (by omega)];omega
  · rw [show 4*a=3*a+a by omega,keep _ (by omega) (by omega)];omega
  · intro z d b;rw [keep _ (by omega) (by omega)];omega
  · intro z p b;have := cap z p;omega
  · let B:=CrestPass.hole a P
    have r : pop B 1 2=1 := by
      rw [popfull]
      intro z d b;change ¬P (3*a+z);rw [keep _ (by omega) (by omega)];omega
    have h : pop B 2 (i+1)=pop G 2 (i+1) := by
      apply popEq
      intro z d b;change ¬P (3*a+z) ↔ _;rw [q _ (by omega),and_iff_right (by omega:z≠1),and_iff_right (by omega:z≠k+m),and_iff_right (by omega:z≠k+(m-1))];exact ⟨Classical.byContradiction,fun p q=>q p⟩
    have g : pop B (i+1) (k+(m-1))=0 := by
      apply pop0; intro z d b;change ¬¬P (3*a+z);rw [keep _ (by omega) (by omega)];omega
    have y : pop B (k+(m-1)) (k+m+1)=2 := by
      rw [popfull]
      · omega
      intro z d b;change ¬P (3*a+z);rw [keep _ (by omega) (by omega)];omega
    have z : pop B (k+m+1) (a+1)=0 := by
      apply pop0;intro z d b;change ¬¬P (3*a+z);rw [keep _ (by omega) (by omega)];omega
    change pop B 1 (a+1)=_
    rw [Rim.popAdd _ (j:=2) (by omega) (by omega),r,
      Rim.popAdd _ (j:=i+1) (by omega) (by omega),h,
      Rim.popAdd B (j:=k+(m-1)) (by omega) (by omega),g,
      Rim.popAdd B (j:=k+m+1) (by omega) (by omega),y,z];omega
  unfold ys
  rw [Rim.popAdd _ (j:=4*a+k+i+1) (by omega) (by omega),
    pop0 (l:=4*a+k+1) (by intro z d b p;have :=cap z p;omega),Nat.zero_add,
    Rim.popAdd _ (j:=4*a+k+m) (by omega) (by omega),
    pop0 (l:=4*a+k+m) (by intro z d b p;have :=cap z p;omega),Nat.add_zero];exact o

theorem water0 (s:Bounds a c k m) (d:Slant.Last a c k m)
    (f:Room a c (3*a) P) (l:3≤i) (u:i≤m-3)
    (q:∀ z,z≤a→(P (3*a+z) ↔ z≠1 ∧ z≠k+m ∧ z≠k+(m-1) ∧ ¬G z))
    (gl:∀ z,G z → 3≤z ∧ z≤i) (e:pop G 3 (i+1)%2=1)
    (cap:∀ z,P z→z≤4*a ∨ 4*a+k+i<z ∧ z<4*a+k+(m-1))
    (o:pop P (4*a+k+i+1) (4*a+k+m)%2=1) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  obtain ⟨p,b,c₀⟩:=spring s f l u q (fun z g=>by have :=gl z g;omega) cap o
  rw [Rim.popAdd _ (j:=3) (by omega) (by omega),
      pop0 (l:=2) (by intro z v w p;have :=gl z p;omega)] at b
  refine Slant.Main.loss s ⟨p,by omega,c₀,2,rfl,by omega,?_,?_⟩ d
  · rw [q _ (by omega)]
    exact ⟨by omega,by omega,by omega,fun g=>by have :=gl _ g;omega⟩
  intro z v w;rw [show z=1 by omega];exact p.q1

theorem h30 (s:Bounds a c k m) (d:Slant.Last a c k m)
    (f:Room a c (3*a) P)
    (q:∀ z,z≤a→(P (3*a+z)↔z≠1 ∧ z≠2 ∧ z≠3 ∧ z≠k+m ∧ z≠k+(m-1)))
    (cap:∀ z,P z→z≤4*a ∨ 4*a+k+3<z ∧ z<4*a+k+(m-1))
    (o:pop P (4*a+k+3+1) (4*a+k+m)%2=1) : ¬Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let G:Board:=fun z=>z=2 ∨ z=3
  obtain ⟨p,b,c₀⟩:=spring (G:=G) (i:=3) s f (by omega) (by omega)
    (by intro z w;rw [q z w];unfold G;omega) (by unfold G;intros;omega) cap o
  rw [popfull (P:=G) (by unfold G;intros;omega)] at b
  intro z
  rcases Slant.choose s p (by omega) c₀ with r|⟨y,v,g⟩
  · exact (Interval.recursion.mp z).2 r
  exact (Interval.recursion.mp z).2 ⟨_,v,g.loss s d⟩

#print axioms water0
#print axioms h30
end
end Screen.DuoPass.Film.High
