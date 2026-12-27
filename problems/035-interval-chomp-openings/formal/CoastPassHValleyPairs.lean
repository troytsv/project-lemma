import CoastPassHValley
namespace Screen.DuoPass.Film.High
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k m n i j r x y z t b u v : Nat} {P Q W R G : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {d g : Nat} {B : Board}

variable (s:Bounds a c k m) (p:Valley a c k m g d v i t B P)
include s p

private theorem bind (z:Nat) (W:Board) (u:Nat)
    (li:2≤z) (ui:z≤i) (ev:z%2=0) (m₀:u=0 ∨ v+1<u ∧ u<g)
    (wb:∀ j,W j → z≤j ∧ j<v) (tw:∀ j,2≤j→j<v→j%2=0→(W j ↔ W (j+1)))
    (px:P (3*a+x)) (py:P (3*a+y)) (ne:x≠y)
    (b:x=z ∧ z≤y ∧ y<g ∨ y=z ∧ z≤x ∧ x<g ∨ z=i ∧ x<g ∧ y<g ∧ min x y=z+1)
    (eq:∀ j,j≤a → (P (3*a+j) ∧ j≠x ∧ j≠y ↔
      j≠g ∧ j≠d ∧ j≠k+m ∧ ¬W j ∧ (u=0 ∨ j≠v+1 ∧ j≠u))) :
    Valley a c k m g d v z u W (duo a c P (3*a+x) (3*a+y)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have bb:=p.key;unfold Point at bb;have :=p.step;have :=p.pos;have :=p.edge;have :=p.e;have :=p.mark
  let R:=duo a c P (3*a+x) (3*a+y)
  have cap (j) (w:R j) : j<4*a+z := by
    have :=p.cap j w.1.1;have t₁:=w.1.2;have t₂:=w.2;unfold D at t₁ t₂
    by_cases h:j=4*a+i
    · have :=p.top j w.1.1 (by omega);omega
    omega
  have head (j) (l:1≤j) (u:j<z) : R (4*a+j) :=
    ⟨⟨p.head _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  refine ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),p.key,p.skip,by omega,li,p.edge,ev,p.ev,
    m₀,wb,tw,?_,?_,(by intro j w;have :=cap j w;omega),(by intro j w h;have :=cap j w;omega),head,?_⟩
  · intro j h;rw [duo_eq,←eq j h];apply and_congr_right;intro _;unfold Gone D;omega
  · have d₁:=toggle (a:=a) (by omega) (by omega) px c
    have d₂:=toggle (a:=a) (by omega) (by omega)
      (show cut a c P (3*a+x) (3*a+y) from ⟨py,by unfold D;omega⟩) c
    have e:=p.debt;unfold hs at e ⊢;unfold duo;omega
  change pop R _ _%2=1
  rw [Rim.popAdd _ (j:=4*a+z) (by omega) (by omega),
    pop0 (l:=4*a+z) (by intro j l u w;have :=cap j w;omega),
    popfull (by intro j l u;obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤j)
                exact head j (by omega) (by omega))]
  omega

theorem Valley.fall (lx:2≤x) (ux:x<i) (eo:x%2=1) (px:P (3*a+x)) :
    ∃ z t W y, cut a c P (3*a+x) y ∧ Valley a c k m g d v z t W (duo a c P (3*a+x) y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have bb:=p.key;unfold Point at bb;have :=p.step;have :=p.pos;have :=p.edge;have :=p.e;have :=p.mark
  let W:Board:=fun j=>B j ∨ j=x-1 ∨ j=x
  have py:=p.haveQ s (x:=x-1) (by omega) (by omega) (by omega)
  refine ⟨x-1,t,W,3*a+(x-1),⟨py,by unfold D;omega⟩,bind s p _ _ _
    (by omega) (by omega) (by omega) p.mark ?_ ?_ px py (by omega) (by omega) ?_⟩
  · intro j w;rcases w with a|a
    · have :=p.band j a;omega
    omega
  · intro j l u e;unfold W
    rw [p.twins j l u e];exact or_congr Iff.rfl (by omega)
  intro j h;rw [p.q _ h];unfold W;by_cases n:B j <;> simp [n] <;> omega

theorem Valley.high (lx:i+1<x) (ux:x<g) (px:P (3*a+x)) (ei:i=v) (et:t=0) :
    ∃ z t W y, cut a c P (3*a+x) y ∧ Valley a c k m g d v z t W (duo a c P (3*a+x) y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have bb:=p.key;unfold Point at bb;have :=p.step;have :=p.pos;have :=p.edge;have :=p.e;have :=p.mark
  have py:P (3*a+(i+1)):= by
    rw [p.q _ (by omega)];exact ⟨by omega,by omega,by omega,fun b=>by have :=p.band _ b;omega,.inl et⟩
  refine ⟨i,x,B,3*a+(i+1),⟨py,by unfold D;omega⟩,bind s p _ _ _
    (by omega) (by omega) (by omega) (by omega) p.band p.twins px py (by omega) (by omega) ?_⟩
  intro j h;rw [p.q _ h];by_cases n:B j <;> simp [n] <;> omega

theorem Valley.next (lx:2≤x) (_ux:x≤a) (px:P (3*a+x))
    (even:pop P (4*a+1) (4*a+min x g)%2≠1) :
    ∃ z t W y, cut a c P (3*a+x) y ∧ Valley a c k m g d v z t W (duo a c P (3*a+x) y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have bb:=p.key;unfold Point at bb;have :=p.step;have :=p.pos;have :=p.edge;have :=p.e;have :=p.mark
  have b:x<g:=by
    apply Nat.lt_of_not_ge;intro h;rw [Nat.min_eq_right h] at even;exact even p.odd
  rw [Nat.min_eq_left (by omega)] at even
  by_cases u:x≤i
  · rw [popfull] at even
    · exact p.fall s lx (by omega) (by omega) px
    intro z l h;obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤z)
    exact p.head z (by omega) (by omega)
  rw [Rim.popAdd _ (j:=4*a+i) (by omega) (by omega),popfull (l:=4*a+1)
      (by intro z l h;obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤z)
          exact p.head z (by omega) (by omega))] at even
  obtain ⟨z,l,h,pz⟩:=popPoint (by omega:pop P (4*a+i) (4*a+x)≠0)
  obtain ⟨w,o,u⟩:=p.top z pz l
  exact p.high s (by omega) b px w o

#print axioms Valley.next
end
end Screen.DuoPass.Film.High
