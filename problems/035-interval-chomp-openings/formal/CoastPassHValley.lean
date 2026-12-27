import CoastPassXMatch
import FanFifthFlowEnd
import ZeroPassTiltFinal
namespace Screen.DuoPass.Film.High
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k m n i j r x y z t b u v : Nat} {P Q W R G : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {d g : Nat} {B : Board}

def Point (k m g d : Nat) :=
  3≤g ∧ g≤m-3 ∧ g%2=1 ∧ m-2≤d ∧ d≤k+g ∨ 4≤g ∧ g≤m-4 ∧ g%2=0 ∧ d=k+(g+1)

def NarrowLaw (a c k m : Nat) : Prop :=
  ∀ {P B : Board} {g d v t : Nat}, Room a c (3*a) P → Point k m g d → 2≤v → v<g → v%2=0 →
  (t=0 ∨ v+1<t ∧ t<g) → (∀ z, B z → 2≤z ∧ z<v) →
  (∀ z, 2≤z → z<v → z%2=0 → (B z ↔ B (z+1))) →
  (∀ z,z≤a→(P (3*a+z) ↔ z≠g ∧ z≠d ∧ z≠k+m ∧ ¬B z ∧ (t=0 ∨ z≠v+1 ∧ z≠t))) →
  (∀ z,P z→z<4*a+m) → ¬goodAt a c off P (3*a+1)

structure Valley (a c k m g d v i t:Nat) (B P:Board) : Prop where
  f : Room a c (3*a) P
  key : Point k m g d
  skip : d≠k-1 ∨ d≠k-2
  step : i≤v
  pos : 2≤i
  edge : v<g
  e : i%2=0
  ev : v%2=0
  mark : t=0 ∨ v+1<t ∧ t<g
  band : ∀ z, B z → i≤z ∧ z<v
  twins : ∀ z, 2≤z → z<v → z%2=0 → (B z ↔ B (z+1))
  q : ∀ z,z≤a→(P (3*a+z) ↔ z≠g ∧ z≠d ∧ z≠k+m ∧ ¬B z ∧ (t=0 ∨ z≠v+1 ∧ z≠t))
  debt : hs a P%2=1
  cap : ∀ z,P z → z<4*a+g
  top : ∀ z,P z → 4*a+i≤z → i=v ∧ t=0 ∧ 4*a+i<z
  head : ∀ z,1≤z → z<i → P (4*a+z)
  odd : pop P (4*a+1) (4*a+g)%2=1

variable (s:Bounds a c k m) (p:Valley a c k m g d v i t B P)
include s p
theorem Valley.haveQ (l:x<i ∨ g<x ∧ x≠k+m) (u:x≤a) (e:x≠d) : P (3*a+x) := by
  have :=p.step;have :=p.edge;have :=p.mark
  rw [p.q _ u]
  have h:=p.key;unfold Point at h;have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  exact ⟨by omega,e,by omega,fun b=>by have :=p.band _ b;omega,by omega⟩

theorem Valley.reserve (z:Nat) :
    ∀ y,∃ j,m<j ∧ j≤k ∧ 3*a+j≠y ∧ 3*a+j≠z ∧ P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have b:=p.key;unfold Point at b
  intro y
  obtain ⟨j,l,h,b,r,n⟩ : ∃ j,m<j ∧ j≤k ∧ 3*a+j≠y ∧ 3*a+j≠z ∧ j≠d := by
    by_cases v₁:3*a+k≠y ∧ 3*a+k≠z ∧ k≠d
    · exact ⟨k,by omega,by omega,v₁⟩
    by_cases v₂:3*a+(k-1)≠y ∧ 3*a+(k-1)≠z ∧ k-1≠d
    · exact ⟨k-1,by omega,by omega,v₂⟩
    by_cases v₃:3*a+(k-2)≠y ∧ 3*a+(k-2)≠z ∧ k-2≠d
    · exact ⟨k-2,by omega,by omega,v₃⟩
    exact ⟨k-3,by omega,by omega,by omega⟩
  exact ⟨j,l,h,b,r,p.haveQ s (by omega) (by omega) n⟩

theorem Valley.upper (l:4*a<x) (w:P x) : Answer a c P x (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have b:=p.key;unfold Point at b;have :=p.pos;have :=p.cap x w;have :=p.step;have :=p.edge
  let R:=duo a c P x (4*a)
  have a₀ : P (4*a) := by
    rw [show 4*a=3*a+a by omega];exact p.haveQ s (by omega) (by omega) (by omega)
  have q (z) (u:z<a) (h:z<i) : R (3*a+z) :=
    ⟨⟨p.haveQ s (.inl h) (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  refine ⟨w,⟨a₀,by unfold D;omega⟩,xMatchAny (P:=R) s (CrestPass.kept s.toSize p.f
    (by omega) (by omega)) (q 0 (by omega) (by omega)) (q 1 (by omega) (by omega))
    (iff_of_false (fun z=>z.2 (.inl rfl)) ?_) (by intro z y;have :=p.cap z y.1.1;omega) ?_ ?_ ?_⟩
  · rw [Nat.add_assoc];intro z;exact ((p.q _ (by omega)).mp z.1.1).2.2.1 rfl
  · rw [Rim.popAdd _ (j:=4*a+g) (by omega) (by omega),
      pop0 (l:=4*a+g) (by intro z l _ y;have :=p.cap z y.1.1;omega),Nat.add_zero]
    have r:=popDrop (P:=P) (Q:=R) (show 4*a+1≤x from l) (p.cap x w) w (by
      intro z v d;unfold R;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega)
    have :=p.odd;omega
  · have r:=toggle (by omega) (Nat.le_refl (4*a)) (show cut a c P x (4*a) from
      ⟨a₀,by unfold D;omega⟩) c
    rw [popEq (P:=CrestPass.hole a (cut a c P x)) (Q:=CrestPass.hole a P)
      (by intro z _ u;apply not_congr;unfold cut;apply and_iff_left;unfold D;omega)] at r
    have h:=p.debt;unfold hs at h;unfold R duo;omega
  intro y
  obtain ⟨j,l,u,m,_,z⟩:=p.reserve s 0 y
  exact ⟨j,l,u,m,⟨z,by unfold D;omega⟩,by unfold D;omega⟩

theorem Valley.cross (l:2≤x) (u:x≤a) (w:P (3*a+x))
    (odd:pop P (4*a+1) (4*a+min x g)%2=1) : Answer a c P (3*a+x) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have b:=p.key;unfold Point at b;have :=p.pos
  let R:=duo a c P (3*a+x) (4*a+1)
  have q (z) (u:z<2) : R (3*a+z) :=
    ⟨⟨p.haveQ s (by omega) (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have cap (z) (y:R z) (e:4*a<z): 4*a+2≤z ∧ z<4*a+min x g := by
    have :=p.cap z y.1.1;have d:=y.1.2;have r:=y.2;unfold D at d r;omega
  refine ⟨w,⟨p.head 1 (by omega) (by omega),by unfold D;omega⟩,xAny (P:=R) s
    (CrestPass.kept s.toSize p.f (by omega) (by omega)) (q 0 (by omega)) (q 1 (by omega))
    (by intro z y;by_cases e:4*a<z;have :=cap z y e;omega;omega) ?_ ?_ ?_⟩
  · rw [Rim.popAdd _ (j:=4*a+min x g) (by omega) (by omega),
      pop0 (l:=4*a+min x g) (by intro z l _ y;have :=cap z y (by omega);omega),Nat.add_zero,
      popEq (Q:=P) (by intro z l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    rw [Rim.popAdd _ (j:=4*a+2) (by omega) (by omega),
      popfull (l:=4*a+1) (by intro z l u;rw [show z=4*a+1 by omega];exact p.head _ (by omega) (by omega))] at odd
    omega
  · rw [popEq (Q:=CrestPass.hole a (cut a c P (3*a+x))) (by
      intro z l u;apply not_congr;unfold R duo cut;apply and_iff_left;unfold D;omega),
      ←toggle (by omega) (by omega) w c]
    have h:=p.debt;unfold hs at h;omega
  intro y
  obtain ⟨j,l,u,m,r,z⟩:=p.reserve s (3*a+x) y
  exact ⟨j,l,u,m,⟨z,by unfold D;omega⟩,by unfold D;omega⟩

#print axioms Valley.cross
#print axioms Valley.upper
end
end Screen.DuoPass.Film.High
