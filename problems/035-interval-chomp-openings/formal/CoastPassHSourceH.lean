import CoastPassHSourceP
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

theorem Sounding.far (law:NestLaw a c k m) (early:Early a c k m)
    (b:g=2 ∨ g=i+1) (l:g+2≤h) (u:h≤m-2 ∨ h=m+1) (e:g=2 ∨ h%2=0 ∨ h=m+1)
    (o:pop P (4*a+k+g+1) (4*a+k+min h m)%2=1) :
    Answer a c P (3*a+(k+h)) (3*a+g) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.lo;have :=p.hi;have :=p.e
  let R:=duo a c P (3*a+(k+h)) (3*a+g)
  have q (z) (v:z≤a) : R (3*a+z) ↔ z≠g ∧ z≠k+h ∧ z≠k+m:=by
    unfold R;rw [duo_eq,p.q _ v];unfold Gone D;omega
  have top (z) (r:R z) (v:4*a<z) : z<4*a+g ∨ 4*a+k+g<z ∧ z<4*a+k+min h m:=by
    have :=p.cap _ r.1.1;have d:=r.1.2;have e:=r.2;unfold D at d e;omega
  have bound (z) (r:R z) (v:4*a+1<z) : z<4*a+(g-1) ∨ 4*a+k+g<z ∧ z<4*a+k+h:=by
    have :=top z r (by omega)
    have d:z≠4*a+i:=by intro d;subst z;exact p.gap r.1.1
    omega
  have w:Inlet a c k m g R:=by
    refine ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),by omega,by omega,
      (q 0 (by omega)).mpr (by omega),(q 1 (by omega)).mpr (by omega),
      fun z l u=>(q _ (by omega)).mpr (by omega),
      (by rw [q _ (by omega)];omega),(by rw [q _ (by omega)];omega),
      ⟨⟨p.head 1 (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
      (fun z r l=>by have :=top z r l;omega),?_,?_,?_⟩
    · unfold hs
      rw [FanFifth.threePop (by omega:1≤g) (by omega) (by omega:1≤k+h)
        (by omega) (by omega) (by omega:1≤k+m) (by omega) (by omega) (by omega)
        (by intro z v w;rw [CrestPass.hole,q _ (by omega)];omega)]
    · let z:=if g=2 then 2 else i
      have step:g=2 ∧ z=2 ∨ g=i+1 ∧ z=i:=by unfold z;split <;> omega
      rw [Rim.popAdd _ (j:=4*a+z) (by omega) (by omega),
        pop0 (l:=4*a+z) (by intro y l u d;have :=bound _ d (by omega);omega),
        popfull (by intro y l u;obtain ⟨y,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤y)
                    exact ⟨⟨p.head y (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)]
      omega
    unfold ys
    rw [Rim.popAdd _ (j:=4*a+k+g+1) (by omega) (by omega),
      pop0 (l:=4*a+k+1) (by intro z l u r;have :=top z r (by omega);omega),Nat.zero_add,
      Rim.popAdd _ (j:=4*a+k+min h m) (by omega) (by omega),
      pop0 (l:=4*a+k+min h m) (by intro z l u r;have :=top z r (by omega);omega),Nat.add_zero,
      popEq (Q:=P) (by intro z l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    exact o
  refine ⟨(p.q _ (by omega)).mpr (by omega),⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,?_⟩
  rcases u with u|u
  · exact Channel.loss s law early ⟨w,⟨l,u⟩,by omega,q,bound⟩
  apply w.back s (by rw [show 4*a=3*a+a by omega,q _ (by omega)];omega)
  by_cases d:g=2
  · exact .inl d
  by_cases d:g=3
  · exact .inr (.inl ⟨d,by intro r;have :=bound _ r (by omega);omega⟩)
  exact .inr (.inr ⟨by omega,(q _ (by omega)).mpr (by omega),(q _ (by omega)).mpr (by omega)⟩)

theorem Sounding.capEnd (law:NestLaw a c k m) (early:Early a c k m) :
    Answer a c P (4*a) (3*a+(i+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.lo;have :=p.hi;have :=p.e
  rw [show 4*a=3*a+(k+(m+1)) by omega]
  apply p.far s law early (.inr rfl) (by omega) (by omega) (by omega)
  have o:=p.right
  rw [Rim.popAdd _ (j:=4*a+k+(i+1)+1) (by omega) (by omega),
    popfull (by intro z l u;obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a+k≤z)
                exact p.full _ (by omega) (by omega))] at o
  rw [Nat.min_eq_right (by omega)];omega

theorem Sounding.headEdge (law:NestLaw a c k m) (early:Early a c k m)
    (l:i+2≤h) (u:h≤m-2) : ¬goodAt a c off P (3*a+(k+h)):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.lo;have :=p.hi;have :=p.e
  by_cases ev:pop P (4*a+k+2) (4*a+k+h)%2=0
  · refine (p.far s law early (g:=2) (.inl rfl) (by omega) (.inl u) (by omega) ?_).reject
    rw [Rim.popAdd _ (j:=4*a+k+2+1) (by omega) (by omega),
      popSingle (by omega) (by omega) (p.full 2 (by omega) (by omega)) (by intros;omega)] at ev
    rw [Nat.min_eq_left (by omega)];omega
  by_cases odd:h%2=1
  · exact (p.up s l u odd (by omega)).reject
  have b:i+2<h:=by
    apply Nat.lt_of_le_of_ne l
    intro e
    rw [popfull (by intro z l u;obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a+k≤z)
                    exact p.full _ (by omega) (by omega))] at ev;omega
  refine (p.far s law early (.inr rfl) (by omega) (.inl u) (by omega) ?_).reject
  rw [Rim.popAdd _ (j:=4*a+k+(i+1)+1) (by omega) (by omega),
    popfull (by intro z l u;obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a+k≤z)
                exact p.full _ (by omega) (by omega))] at ev
  rw [Nat.min_eq_left (by omega)];omega

#print axioms Sounding.capEnd
#print axioms Sounding.headEdge
end
end Screen.DuoPass.Film.High
