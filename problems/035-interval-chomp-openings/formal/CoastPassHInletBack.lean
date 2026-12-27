import CoastPassHInlet
namespace Screen.DuoPass.Film.High
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k m n i j r x y z t b u v : Nat} {P Q W R G : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {d g : Nat} {B : Board}
variable {h:Nat}
open Dawn
variable (s:Bounds a c k m) (p:Inlet a c k m g P)
include s p

theorem Inlet.top (no:¬P (4*a)) (x:Nat) (l:4*a<x) (u:x<4*a+g)
    (px:P x) : Answer a c P x (3*a+(m+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.l;have :=p.u
  let R:=duo a c P x (3*a+(m+1))
  have v:cut a c P x (3*a+(m+1)):=⟨p.mid _ (by omega) (by omega),by unfold D;omega⟩
  refine ⟨px,v,xMatch (P:=R) s (CrestPass.kept s.toSize p.f (by omega) (by omega))
    ⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨p.q1,by unfold D;omega⟩,by unfold D;omega⟩
    (iff_of_false (fun r=>no r.1.1) (by rw [Nat.add_assoc];exact fun r=>p.hm r.1.1)) ?_ ?_ ?_ ?_⟩
  · intro z b;by_cases d:4*a<z
    · have :=p.cap _ b.1.1 d;have r:=b.2;unfold D at r;omega
    omega
  · have r:=popDrop (Q:=R) (by omega:4*a+1≤x) (by omega:x<4*a+m+1) px (by
      intro z l u;unfold R;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega)
    have :=p.e;omega
  · change hs a (cut a c (cut a c P x) (3*a+(m+1)))%2=0
    rw [dual s v (by omega) (by omega),FifthHigh.extra l];have :=p.d;omega
  apply maxTwo (i:=m+1) (j:=m+1)
  intro z l u b;unfold CrestPass.hole R at b
  rw [duo_eq,and_iff_right (p.mid z l (by omega))] at b
  unfold Gone D at b;omega

theorem Inlet.pair (no:¬P (4*a)) (x:Nat) (l:4*a+k<x)
    (px:P x) : Answer a c P (3*a+1) x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.l;have :=p.u;have :=p.cap x px (by omega)
  let R:=duo a c P (3*a+1) x
  refine ⟨p.q1,⟨px,by unfold D;omega⟩,paired (P:=R) s
    (CrestPass.kept s.toSize p.f (by omega) (by omega))
    ⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩ (fun r=>r.1.2 (.inl rfl))
    (fun z v u=>⟨⟨p.mid _ v u,by unfold D;omega⟩,by unfold D;omega⟩)
    ?_ ?_ ?_ (iff_of_false (fun r=>no r.1.1) (fun r=>p.hm r.1.1)) ?_⟩
  · intro z b h;have :=p.cap _ b.1.1 h;have r:=b.1.2;unfold D at r;omega
  · change hs a (cut a c (cut a c P (3*a+1)) x)%2=0
    rw [FifthHigh.extra (by omega),dual s p.q1 (by omega) (by omega)];have :=p.d;omega
  · have r:=popDrop (Q:=R) (by omega:4*a+k+1≤x) (by omega:x<5*a) px (by
      intro z l u;unfold R;rw [duo_eq];apply and_congr_right;intro v
      have :=p.cap _ v (by omega);unfold Gone D;omega)
    have w:=p.o;unfold ys at w;omega
  intro r;have :=p.cap _ r.1.1 (by omega);omega

theorem Inlet.play (no:¬P (4*a)) (l:4≤g) (q2:P (3*a+2)) (q3:P (3*a+3))
    (x:Nat) (b:2≤x) (u:x<a) (px:P (3*a+x)) (ev:ys a k (cut a c P (3*a+x))%2=1) :
    ¬goodAt a c off P (3*a+x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.l;have :=p.u
  let y:=if x=2 then 3 else 2
  have z:x=2 ∧ y=3 ∨ x≠2 ∧ y=2:=by unfold y;split <;> omega
  have py:cut a c P (3*a+x) (3*a+y):=⟨by rcases z with t|t <;> rw [t.2] <;> assumption,
    by unfold D;omega⟩
  let R:=duo a c P (3*a+x) (3*a+y)
  have rail:Rail a c k R:=by
    refine ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),
      ⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨p.q1,by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨p.tip,by unfold D;omega⟩,by unfold D;omega⟩,?_⟩
    intro z h d
    have low:4*a<z:=by apply Nat.lt_of_le_of_ne d;intro eq;subst z;exact no h.1.1
    have :=p.cap _ h.1.1 low;have d₀:=h.1.2;have d₁:=h.2;unfold D at d₀ d₁;omega
  apply Answer.reject (y:=3*a+y)
  refine ⟨px,py,FifthHigh.Odd.loss s (evenTop s) (closeBoth s).1 ⟨rail,?_,?_,?_⟩ (fun t=>p.hm t.1.1)⟩
  · intro t;have v₁:=t.1.2;have v₂:=t.2;unfold D at v₁ v₂;omega
  · unfold duo;rw [dual s py (by omega) (by omega),dual s px (by omega) u];have :=p.d;omega
  unfold ys;rw [popEq (Q:=cut a c P (3*a+x))];exact ev
  intro z l u;apply and_iff_left_of_imp;intro t;have :=p.cap _ t.1 (by omega)
  unfold D;omega

#print axioms Inlet.play
#print axioms Inlet.pair
#print axioms Inlet.top

theorem Inlet.back (no:¬P (4*a)) (sml:g=2 ∨ g=3 ∧ ¬P (4*a+2) ∨
    4≤g ∧ P (3*a+2) ∧ P (3*a+3)) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.l;have :=p.u
  by_cases h:g≤3
  · have rail:Rail a c k P:=by
      refine ⟨p.f,p.q0,p.q1,p.tip,?_⟩
      intro z b d
      have w:4*a<z:=by apply Nat.lt_of_le_of_ne d;intro eq;subst z;exact no b
      have :=p.cap z b w
      by_cases e:z=4*a+2
      · subst z;have m:¬P (4*a+2):=by rcases sml with h|h|h <;> first | omega | exact h.2
        contradiction
      omega
    rcases sml with rfl|t|t
    · exact FifthHigh.Odd.loss s (evenTop s) (closeBoth s).1 ⟨rail,p.gap,p.d,p.o⟩ p.hm
    · exact Dawn.fall s (evenTop s) (closeBoth s).1 (closeBoth s).2 rail p.d p.o
        (by have :=p.gap;rwa [t.1] at this) p.hm
    omega
  obtain ⟨b,q₂,q₃⟩:4≤g ∧ P (3*a+2) ∧ P (3*a+3):=by rcases sml with t|t|t <;> first | omega | exact t
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,w,d⟩
  by_cases l:x≤3*a
  · exact allLow s p.f p.q0 p.q1 (p.mid _ (by omega) (by omega)) x l ⟨w,d⟩
  by_cases u:4*a<x
  · rcases p.cap _ w u with v|⟨v,r⟩
    · exact (p.top s no _ u v w).reject ⟨w,d⟩
    exact ((p.pair s no _ (by omega) w).flip (by unfold D;omega)).reject ⟨w,d⟩
  have ne:x≠4*a:=by intro e;subst x;contradiction
  obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
  by_cases e:x=1
  · subst x
    have o:=p.o;unfold ys at o
    obtain ⟨z,l,u,h⟩:=popPoint (by omega:pop P (4*a+k+1) (5*a)≠0)
    exact (p.pair s no _ (by omega) h).reject ⟨w,d⟩
  by_cases v:ys a k (cut a c P (3*a+x))%2=0
  · exact (p.air s _ (by omega) (by omega) w v).reject ⟨w,d⟩
  exact p.play s no b q₂ q₃ x (by omega) (by omega) w (by omega) ⟨w,d⟩

#print axioms Inlet.back
end
end Screen.DuoPass.Film.High
