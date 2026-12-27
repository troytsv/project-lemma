import CoastPassHValleyPairs
import CrestPassDawnShift
import ForkDryFanOne
namespace Screen.DuoPass.Film.High
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k m n i j r x y z t b u v : Nat} {P Q W R G : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {d g : Nat} {B : Board}


theorem Valley.loss (s:Bounds a c k m) (law:NarrowLaw a c k m)
    (p:Valley a c k m g d v i t B P) : Loss a c off P := by
  induction ctr:count P (5*a) using Nat.strongRecOn generalizing P i t B with
  | ind t₀ ih =>
    have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have bb:=p.key;unfold Point at bb;have :=p.step;have :=p.pos;have :=p.edge;have :=p.e;have :=p.mark
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,h,o⟩
    by_cases low:x≤3*a
    · have q0:=p.haveQ s (x:=0) (by omega) (by omega) (by omega)
      have q1:=p.haveQ s (x:=1) (by omega) (by omega) (by omega)
      rcases p.skip with sk|sk
      · exact allLow s p.f q0 q1 (p.haveQ s (by omega) (by omega) sk.symm) x low ⟨h,o⟩
      exact Shift.allLow s p.f q0 q1 (p.haveQ s (by omega) (by omega) sk.symm) x low ⟨h,o⟩
    by_cases hi:4*a<x
    · exact (p.upper s hi h).reject ⟨h,o⟩
    by_cases one:x=3*a+1
    · subst x
      exact law p.f p.key (by omega) p.edge p.ev p.mark
        (fun z b=>by have :=p.band z b;omega) p.twins p.q
        (fun z b=>by have :=p.cap z b;omega) ⟨h,o⟩
    obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
    by_cases odd:pop P (4*a+1) (4*a+min x g)%2=1
    · exact (p.cross s (by omega) (by omega) h odd).reject ⟨h,o⟩
    obtain ⟨z,t,W,y,q,r⟩:=p.next s (by omega) (by omega) h odd
    have dec:=size_down (Q:=duo a c P (3*a+x) y) (fun _ p=>p.1.1) h
      (fun w=>w.1.2 (.inl rfl)) (5*a) (by omega)
    exact (Interval.recursion.mp o).2 ⟨y,q,ih _ (ctr ▸ dec) r rfl⟩

theorem dry (s:Bounds a c k m) (f:Room a c (3*a) P)
    (r:Point k m g d) (l:2≤i) (u:i<g) (e:i%2=0)
    (q:∀ z,z≤a→(P (3*a+z) ↔ z≠g ∧ z≠d ∧ z≠k+m))
    (cap:∀ z,P z→z<4*a+g) (head:∀ z,1≤z→z<i→P (4*a+z)) (gap:¬P (4*a+i))
    (odd:pop P (4*a+1) (4*a+g)%2=1) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have key:=r;unfold Point at key
  have law:NarrowLaw a c k m:=by
    intro P B g d v t f r l u e p b z q cap
    exact FanFifth.dryOne s f r l u e p b z q cap
  refine Valley.loss (g:=g) (d:=d) (i:=i) (v:=i) (B:=fun _=>False) (t:=0) s law
    ⟨f,r,by omega,Nat.le_refl _,l,u,e,e,.inl rfl,by simp,by simp,?_,?_,cap,?_,head,odd⟩
  · intro z b;rw [q _ b];simp
  · have g₀:hs a P=3 := FanFifth.threePop (by omega:1≤g) (by omega) (by omega:1≤d)
      (by omega) (by omega) (by omega:1≤k+m) (by omega) (by omega) (by omega)
      (by intro z w b;unfold CrestPass.hole;rw [q _ (by omega)];omega)
    omega
  intro z h b
  exact ⟨rfl,rfl,Nat.lt_of_le_of_ne b (by rintro rfl;contradiction)⟩

#print axioms dry
end
end Screen.DuoPass.Film.High
