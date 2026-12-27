import CoastPassHSounding
namespace Screen.DuoPass.Film.High
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k m n i j r x y z t b u v : Nat} {P Q W R G : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {d g : Nat} {B : Board}

variable {h:Nat}
open FifthHigh.Fork
variable (s:Bounds a c k m) (p:Sounding a c k m i P)
include s p

theorem Sounding.dry (r:Point k m g d) (u:i<g)
    (top:∀ y,P y → 4*a+g≤y → D a c (3*a+g) y ∨ D a c (3*a+d) y)
    (left:pop P (4*a+1) (4*a+g)%2=1) : Answer a c P (3*a+d) (3*a+g):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.lo;have :=p.hi;have :=p.e;have key:=r;unfold Point at key
  let R:=duo a c P (3*a+d) (3*a+g)
  refine ⟨(p.q _ (by omega)).mpr (by omega),⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    High.dry (P:=R) s (CrestPass.kept s.toSize p.f (by omega) (by omega)) r p.lo u p.e ?_ ?_
      (fun z l u=>⟨⟨p.head _ l u,by unfold D;omega⟩,by unfold D;omega⟩)
      (fun t=>p.gap t.1.1) ?_⟩
  · intro z b;unfold R;rw [duo_eq,p.q _ b];unfold Gone D;omega
  · intro y b;apply Nat.lt_of_not_ge;intro l
    exact b.2 ((top _ b.1.1 l).resolve_right b.1.2)
  rw [popEq (Q:=P) (by intro y l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
  exact left

theorem Sounding.center (l:m-2≤d) (u:d≤k+(i+1)) (e:d=m-2→¬P (4*a+k+(m-1))) :
    Answer a c P (3*a+d) (3*a+(i+1)):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.lo;have :=p.hi;have :=p.e
  refine p.dry s (.inl ⟨by omega,by omega,by omega,l,u⟩) (by omega) ?_ ?_
  · intro y w b
    have :=p.cap _ w
    by_cases r:d=m-2 ∧ y=4*a+k+(m-1)
    · exact False.elim (e r.1 (by rwa [←r.2]))
    unfold D;omega
  rw [show 4*a+(i+1)=4*a+i+1 by omega,grow _ (by omega),bit0 p.gap,
    popfull (by intro z l u;obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤z)
                exact p.head _ (by omega) (by omega))]
  omega

theorem Sounding.tip :
    Answer a c P (4*a-2) (3*a+(k+2)):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.lo;have :=p.hi;have :=p.e
  let R:=duo a c P (4*a-2) (3*a+(k+2))
  have hi:P (4*a-2):=by rw [show 4*a-2=3*a+(k+(m-1)) by omega,p.q _ (by omega)];omega
  refine ⟨hi,⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,wetEnd (P:=R) s
    (CrestPass.kept s.toSize p.f (by omega) (by omega)) p.lo p.hi p.e ?_ ?_
    (fun z l u=>⟨⟨p.head _ l u,by unfold D;omega⟩,by unfold D;omega⟩)
    (fun t=>p.gap t.1.1) ?_⟩
  · intro z b;unfold R;rw [duo_eq,p.q _ b];unfold Gone D;omega
  · intro y b;have :=p.cap _ b.1.1;have t:=b.2;unfold D at t;omega
  rw [popEq (Q:=P) (by intro y l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
  exact p.left

theorem Sounding.up (l:i+2≤h) (u:h≤m-2) (e:h%2=1)
    (v:pop P (4*a+k+2) (4*a+k+h)%2=1) : Answer a c P (3*a+(k+h)) (3*a+(h-1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.lo;have :=p.hi;have :=p.e
  refine p.dry s (.inr ⟨by omega,by omega,by omega,by omega⟩) (by omega) ?_ ?_
  · intro z d l;have :=p.cap _ d;unfold D;omega
  have q:=p.right;rw [Rim.popAdd _ (j:=4*a+k+h) (by omega) (by omega)] at q
  rcases p.sep (h-1) (by omega) (by omega) with w|w
  · exact w
  rw [show 4*a+k+(h-1)+1=4*a+k+h by omega] at w;omega

theorem Sounding.oddP (l:3≤g) (u:g≤m-3) (e:g%2=1)
    (v:pop P (4*a+1) (4*a+g)%2=1) :
    Answer a c P (3*a+g) (3*a+(m+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.lo;have :=p.hi;have :=p.e
  have b:i<g:=by
    apply Nat.lt_of_not_ge;intro w
    rw [popfull (by intro z l u;obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤z)
                    exact p.head _ (by omega) (by omega))] at v;omega
  refine (p.dry s (.inl ⟨l,u,e,by omega,by omega⟩) b ?_ v).flip (by unfold D;omega)
  intro z b h;have :=p.cap _ b;unfold D;omega

#print axioms Sounding.dry
#print axioms Sounding.center
#print axioms Sounding.tip
#print axioms Sounding.up
#print axioms Sounding.oddP
end
end Screen.DuoPass.Film.High
