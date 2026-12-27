import CoastPassHRillRise
namespace Screen.DuoPass.Film.High
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k m n i j r x y z t b u v : Nat} {P Q W R G : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {d g : Nat} {B : Board}

variable {h:Nat}

def NestLaw (a c k m:Nat) := ∀ {g h:Nat} {P:Board}, Room a c (3*a) P → 3≤g → g+2≤h → h≤m-2 →
  g%2=1 → h%2=0 → (∀ z,z≤a→(P (3*a+z) ↔ z≠1 ∧ z≠g ∧ z≠k+h ∧ z≠k+m)) →
  (∀ z,P z→4*a<z→4*a+k+g<z ∧ z<4*a+k+h) → ys a k P%2=0 → ¬goodAt a c off P (3*a-1)

theorem Rill.loss (s:Bounds a c k m) (e:g=2 ∨ g%2=1 ∧ h%2=0)
    (guard:g≠2 → NestLaw a c k m) (p:Rill a c k m g h P) : Loss a c off P := by
  induction n:count P (5*a) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.l;have :=p.u;have :=p.w
    have q0:P (3*a):=(p.q 0 (by omega)).mpr (by omega)
    have q1:¬P (3*a+1):=by rw [p.q _ (by omega)];omega
    have qk:=(p.q (k-1) (by omega)).mpr (by omega)
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,px,z⟩
    by_cases b:x=3*a-1
    · subst x
      by_cases r:g=2
      · exact AtEnd.low (j:=3) s p.f q0 q1 qk
          ⟨by omega,rfl,(p.q _ (by omega)).mpr (by omega),
            by intro z l u;rw [p.q _ (by omega)];omega⟩ (by omega) ⟨px,z⟩
      exact guard r p.f (by omega) p.u p.w (by omega) (by omega) p.q p.cap p.ev ⟨px,z⟩
    by_cases l:x≤3*a
    · exact Slant.floor s p.f q0 q1 (p.a0 s) qk
        (fun z w l=>by have :=p.cap z w l;omega) l b ⟨px,z⟩
    by_cases top:4*a<x
    · have :=p.cap x px top
      obtain ⟨y,yl,yu,q,d⟩:=popOther (by omega:4*a+k+1≤x) (by omega) px p.ev
      obtain ⟨qr,_,sub⟩:=Narrow.upperPair (a:=a) top (by omega) (by omega) yu px q d.symm c
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) px
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      refine (Interval.recursion.mp z).2 ⟨y,⟨q,by unfold D;omega⟩,ih _ (n ▸ dec)
        ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),p.l,p.u,p.w,
          fun z h=>(qr _ (by omega)).trans (p.q z h),fun z b=>p.cap _ b.1.1,?_⟩ rfl⟩
      have q:=sub (4*a+k+1) (5*a) (by omega) (by omega) yl yu (by omega)
      have w:=p.ev;unfold ys at w ⊢;unfold duo at q;omega
    by_cases eq:x=4*a
    · subst x
      have zero:ys a k (cut a c P (3*a+(k-1)))=0:=by
        apply pop0;intro z u w v;exact v.2 (by unfold D;omega)
      exact ((p.match s (by omega) (by omega) qk (by rw [zero])).flip
        (by unfold D;omega)).reject ⟨px,z⟩
    by_cases b:ys a k (cut a c P x)%2=0
    · exact (p.match s (by omega) (by omega) px b).reject ⟨px,z⟩
    exact p.rise s (by omega) (by omega) px (by omega) ⟨px,z⟩

theorem portTwo (s:Bounds a c k m) (p:Rill a c k m 2 h P) : Loss a c off P :=
  p.loss s (.inl rfl) (by intro n;contradiction)

#print axioms portTwo
#print axioms Rill.loss
end
end Screen.DuoPass.Film.High
