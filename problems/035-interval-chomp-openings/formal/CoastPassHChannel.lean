import CoastPassHInletBack
namespace Screen.DuoPass.Film.High
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k m n i j r x y z t b u v : Nat} {P Q W R G : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {d g : Nat} {B : Board}
variable {h:Nat}
open Dawn

def Early (a c k m:Nat) : Prop := ∀ {P:Board} {i h t:Nat},Room a c (3*a) P →
    4≤i → i+4≤h → h≤m-2 → i%2=0 → h%2=0 →
    (∀ z,z≤a→(P (3*a+z) ↔ z≠i+1 ∧ z≠k+h ∧ z≠k+m)) →
    (∀ z,P z→4*a<z→z<4*a+i ∨ 4*a+k+(i+1)<z ∧ z<4*a+k+h) →
    P (4*a+1) → ys a k P%2=1 → 3≤t → t≤i → ¬goodAt a c off P (3*a+t)

structure Channel (a c k m g h:Nat) (P:Board) : Prop extends Inlet a c k m g P where
  range:g+2≤h ∧ h≤m-2
  par:g=2 ∨ g%2=1 ∧ h%2=0
  q:∀ z,z≤a→(P (3*a+z) ↔ z≠g ∧ z≠k+h ∧ z≠k+m)
  bound:∀ z,P z→4*a+1<z→z<4*a+(g-1) ∨ 4*a+k+g<z ∧ z<4*a+k+h

variable (s:Bounds a c k m) (p:Channel a c k m g h P)
include s p
theorem Channel.pair (law:NestLaw a c k m) (x:Nat) (l:4*a+k<x) (w:P x) :
    Answer a c P (3*a+1) x:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.l;have :=p.u;have :=p.range;have :=p.bound _ w (by omega)
  let R:=duo a c P (3*a+1) x
  refine ⟨p.q1,⟨w,by unfold D;omega⟩,Rill.loss (P:=R) s p.par (fun _=>law)
    ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),p.l,p.range.1,p.range.2,?_,?_,?_⟩⟩
  · intro z v;unfold R;rw [duo_eq,p.q _ v];unfold Gone D;omega
  · intro z q d;have :=q.1.2;unfold D at this;exact (p.bound z q.1.1 (by omega)).resolve_left (by omega)
  have r:=popDrop (Q:=R) (by omega:4*a+k+1≤x) (by omega:x<5*a) w (by
    intro z l u;unfold R;rw [duo_eq];apply and_congr_right;intro v
    have :=p.bound _ v (by omega);unfold Gone D;omega)
  have o:=p.o;unfold ys at o ⊢;omega

theorem Channel.match (x:Nat) (l:2≤x) (u:x<a) (w:P (3*a+x))
    (v:x=2 ∨ g<x) (odd:ys a k (cut a c P (3*a+x))%2=1) : Answer a c P (3*a+x) (4*a):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.l;have :=p.u;have :=p.range;have :=p.par
  let R:=duo a c P (3*a+x) (4*a)
  have nv:¬(m<x ∧ x≤k):=by
    intro e;unfold ys at odd
    rw [pop0 (by intro z l u r;exact r.2 (by unfold D;omega))] at odd;omega
  let b:=if x=2 then 2 else g
  have step:x=2 ∧ b=2 ∨ g<x ∧ b=g:=by unfold b;split <;> omega
  have q (z) (l:z<a):R (3*a+z) ↔ z≠g ∧ z≠k+h ∧ z≠k+m ∧ z≠x:=by
    unfold R;rw [duo_eq,p.q _ (by omega)];unfold Gone D;omega
  have a₀:cut a c P (3*a+x) (4*a):=⟨by rw [show 4*a=3*a+a by omega,p.q _ (by omega)];omega,
    by unfold D;omega⟩
  refine ⟨w,a₀,Inlet.back (g:=b) (P:=R) s
    ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),by omega,by omega,
      (q 0 (by omega)).mpr (by omega),(q _ (by omega)).mpr (by omega),
      (fun _ l u=>(q _ (by omega)).mpr (by omega)),(by rw [q _ (by omega)];omega),
      (by rw [q _ (by omega)];omega),⟨⟨p.tip,by unfold D;omega⟩,by unfold D;omega⟩,
      ?_,?_,?_,?_⟩ (fun z=>z.2 (.inl rfl)) ?_⟩
  · intro z r d;have :=p.cap _ r.1.1 d;have t:=r.1.2;unfold D at t;omega
  · have r:=p.d;unfold hs at r ⊢;unfold R duo
    rw [←toggle (by omega) (by omega) a₀ c,←toggle (by omega) (by omega) w c];omega
  · by_cases e:x=2
    · subst x
      rw [popSingle (by omega) (by omega) (show R (4*a+1) from
          ⟨⟨p.tip,by unfold D;omega⟩,by unfold D;omega⟩)
          (by intro z l u r;have :=r.1.2;unfold D at this;omega)]
    rw [popEq (Q:=P)];exact p.e
    intro z l u;unfold R;rw [duo_eq];apply and_iff_left_of_imp;intro r
    have :=p.cap _ r (by omega);unfold Gone D;omega
  · unfold ys;rw [popEq (Q:=cut a c P (3*a+x))];exact odd
    intro z l u;unfold R duo;apply and_iff_left;unfold D;omega
  by_cases e:b=2
  · exact .inl e
  by_cases d:b=3
  · exact .inr (.inl ⟨d,by intro r;have :=p.bound _ r.1.1 (by omega);omega⟩)
  exact .inr (.inr ⟨by omega,(q _ (by omega)).mpr (by omega),(q _ (by omega)).mpr (by omega)⟩)

#print axioms Channel.pair
#print axioms Channel.match
end
end Screen.DuoPass.Film.High
