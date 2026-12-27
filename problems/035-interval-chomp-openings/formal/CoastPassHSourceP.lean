import CoastPassHBank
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

theorem Sounding.high (l:2≤j) (u:j≤m-3) (left:pop P (4*a+1) (4*a+j)%2=1)
    (right:pop P (4*a+k+j+1) (4*a+k+m)%2=0) :
    Answer a c P (3*a+j) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.lo;have :=p.hi;have :=p.e
  let R:=duo a c P (3*a+j) (4*a+1)
  have q (z) (b:z≤a) : R (3*a+z) ↔ z≠j ∧ z≠k+m:=by
    unfold R;rw [duo_eq,p.q _ b];unfold Gone D;omega
  have top (z) (r:R z) (l:4*a<z):4*a+2≤z ∧ z<4*a+j ∨ 4*a+k+j<z ∧ z<4*a+k+m:=by
    have :=p.cap _ r.1.1;have d:=r.1.2;have e:=r.2;unfold D at d e;omega
  have tip:=p.head 1 (by omega) (by omega)
  refine ⟨(p.q _ (by omega)).mpr (by omega),⟨tip,by unfold D;omega⟩,
    Film.merge (P:=R) s (CrestPass.kept s.toSize p.f (by omega) (by omega))
      ((q 0 (by omega)).mpr (by omega)) ((q 1 (by omega)).mpr (by omega)) ?_ ?_ ?_ ?_
      (fun t l u=>(q _ (by omega)).mpr (by omega))
      ⟨j,l,by omega,by rw [q _ (by omega)];omega⟩
      (.inr (by intro r;have :=top _ r (by omega);omega))⟩
  · intro z r;unfold segment;by_cases d:4*a<z
    · have :=top _ r d;omega
    omega
  · rw [Rim.popAdd _ (j:=4*a+j) (by omega) (by omega),
      pop0 (l:=4*a+j) (by intro z l u r;have :=top _ r (by omega);omega),Nat.add_zero,
      popEq (Q:=P) (by intro z l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    rw [Rim.popAdd _ (j:=4*a+2) (by omega) (by omega),
      popSingle (by omega) (by omega) tip (by intros;omega)] at left;omega
  · rw [Rim.popAdd _ (j:=4*a+k+j+1) (by omega) (by omega),
      pop0 (l:=4*a+k+1) (by intro z l u r;have :=top _ r (by omega);omega),Nat.zero_add,
      Rim.popAdd _ (j:=4*a+k+m) (by omega) (by omega),
      pop0 (l:=4*a+k+m) (by intro z l u r;have :=top _ r (by omega);omega),Nat.add_zero,
      popEq (Q:=P) (by intro z l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    exact right
  rw [FanFifth.twoPop (by omega:1≤j) (by omega) (by omega:1≤k+m) (by omega)
    (by omega) (by intro z l u;rw [CrestPass.hole,q _ (by omega)];omega)]

theorem Sounding.two : Answer a c P (3*a+2) (4*a+1):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.lo;have :=p.hi;have :=p.e
  apply p.high s (by omega) (by omega)
  · rw [popSingle (by omega) (by omega) (p.head 1 (by omega) (by omega)) (by intros;omega)]
  have o:=p.right
  rw [Rim.popAdd _ (j:=4*a+k+2+1) (by omega) (by omega),
    popSingle (by omega) (by omega) (p.full 2 (by omega) (by omega)) (by intros;omega)] at o
  omega

theorem Sounding.evenP (l:4≤j) (u:j≤m-2) (e:j%2=0)
    (right:pop P (4*a+k+j+1) (4*a+k+m)%2=1) :
    Answer a c P (3*a+j) (3*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.lo;have :=p.hi;have :=p.e
  let R:=duo a c P (3*a+j) (3*a+2)
  have top (z) (r:R z) (l:4*a+1<z) : 4*a+k+j<z ∧ z<4*a+k+m := by
    have :=p.cap _ r.1.1;have d:=r.1.2;have e:=r.2;unfold D at d e;omega
  refine ⟨(p.q _ (by omega)).mpr (by omega),⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    FanFifth.Shore.loss (i:=2) (j:=j) (P:=R) s
      ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),.inl ⟨rfl,l,u,e⟩,?_,
        ⟨⟨p.head 1 (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
        (fun z r l=>by have :=top _ r l;omega),?_⟩⟩
  · intro z b;unfold R;rw [duo_eq,p.q _ b];unfold Gone D;omega
  unfold ys
  rw [Rim.popAdd _ (j:=4*a+k+j+1) (by omega) (by omega),
    pop0 (l:=4*a+k+1) (by intro z l u r;have :=top _ r (by omega);omega),Nat.zero_add,
    Rim.popAdd _ (j:=4*a+k+m) (by omega) (by omega),
    pop0 (l:=4*a+k+m) (by intro z l u r;have :=top _ r (by omega);omega),Nat.add_zero,
    popEq (Q:=P) (by intro z l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
  exact right

theorem Sounding.cross (l:3≤j) (u:j≤m-3) (left:pop P (4*a+1) (4*a+j)%2=0)
    (right:pop P (4*a+k+j+1) (4*a+k+m)%2=1) :
    ¬goodAt a c off P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.lo;have :=p.hi;have :=p.e
  obtain ⟨x,b,r,w⟩:=popPoint (by omega:pop P (4*a+k+j+1) (4*a+k+m)≠0)
  let R:=duo a c P (3*a+j) x
  apply Answer.reject (y:=x)
  refine ⟨(p.q _ (by omega)).mpr (by omega),⟨w,by unfold D;omega⟩,FanFifth.splitAll (P:=R) s
    (CrestPass.kept s.toSize p.f (by omega) (by omega)) l u ?_ ?_ ?_ ?_⟩
  · intro z v;unfold R;rw [duo_eq,p.q _ v];unfold Gone D;omega
  · intro z q;have :=p.cap _ q.1.1;have d:=q.1.2;unfold D at d;omega
  · rw [popEq (Q:=P) (by intro z l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    exact left
  have d:=popDrop (Q:=R) b r w (by
    intro z l u;unfold R;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega)
  omega

#print axioms Sounding.two
#print axioms Sounding.cross
#print axioms Sounding.evenP
end
end Screen.DuoPass.Film.High
