import CoastPassXEven
import FanFifthEndOne
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo

open FifthHigh
theorem Arc.holes (s : Bounds a c k m) (p : Arc a c k m i j v P) : hs a P%2=1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have l:=p.l;have u:=p.u;have e:=p.odd;have b:=p.key;have v':=p.mark
  have t:j≥m-1 ∧ j<k+m := by omega
  have ij:i≠j:=by omega
  clear b
  let W : Board:=fun z=>z=i ∨ z=j ∨ z=k+m
  have r : pop W 1 (a+1)=3:=threePop (by omega : 1≤i) (by omega) (by omega : 1≤j)
    (by omega) (by omega) (by omega : 1≤k+m) (by omega) (by omega) (by omega) (by intros;rfl)
  unfold hs
  by_cases h:v=0
  · rw [popEq (Q:=W) (by intro z l h';unfold W CrestPass.hole;rw [p.q _ (by omega)];omega),r]
  let T : Board:=fun z=>W z ∨ z=3
  have a₁:=popDrop (P:=T) (Q:=W) (by omega : 1≤3) (by omega : 3<a+1) (Or.inr rfl)
    (by intro z l u;unfold T W;omega)
  have a₂:=popDrop (P:=CrestPass.hole a P) (Q:=T) (by omega : 1≤v) (by omega : v<a+1)
    (by unfold CrestPass.hole;rw [p.q _ (by omega)];omega)
    (by intro z l u;unfold T W CrestPass.hole;rw [p.q _ (by omega)];omega)
  omega

theorem Arc.cross (s : Bounds a c k m) (p : Arc a c k m i j v P)
    (a' : 2≤x) (b' : x≤a) (d : P (3*a+x))
    (e : v≠0 ∨ i≤x ∨ x=2 ∨ x%2=1) :
    Answer a c P (3*a+x) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have l:=p.l;have u:=p.u;have e:=p.odd;have b:=p.key;have v':=p.mark
  have t : j≥m-1 ∧ j<k+m := by omega
  clear b
  let R:=Interval.duo a c P (3*a+x) (4*a+1)
  have q (z) (b:z≤a) : R (3*a+z) ↔ P (3*a+z) ∧ z≠x := by
    unfold R Interval.duo cut
    rw [and_iff_left (by unfold D;omega : ¬D a c (4*a+1) (3*a+z)),
      show ¬D a c (3*a+x) (3*a+z) ↔ z≠x by unfold D;omega]
  have h (z) (b:3≤z) (f:z≤m) : R (4*a+z) ↔ P (4*a+z) ∧ z<x := by
    unfold R Interval.duo cut
    rw [and_iff_left (by unfold D;omega : ¬D a c (4*a+1) (4*a+z))]
    apply and_congr_right;intro q;unfold D;omega
  have cap (z) (r:R z) (b:4*a<z) : 4*a+3≤z ∧ z<4*a+i ∧ v=0 :=
    p.cap _ r.1.1 (by have :=r.2;unfold D at this;omega)
  refine ⟨d,⟨p.tip,by unfold D;omega⟩,Narrow.xAny s (P:=R)
    (kept s.toSize p.f (by omega) (by omega))
    ((q 0 (by omega)).mpr ⟨(p.q _ (by omega)).mpr (by omega),by omega⟩)
    ((q 1 (by omega)).mpr ⟨(p.q _ (by omega)).mpr (by omega),by omega⟩) ?_ ?_ ?_ ?_⟩
  · intro z r;by_cases b:z≤4*a
    · exact .inl b
    have :=cap _ r (by omega);omega
  · rw [Rim.popAdd _ (j:=4*a+i) (by omega) (by omega),
      Rim.popAdd _ (j:=4*a+3) (by omega) (by omega),
      pop0 (l:=4*a+i) (by intro z l u r;have :=cap _ r (by omega);omega),
      pop0 (l:=4*a+2) (by intro z l u r;have :=cap _ r (by omega);omega),Nat.zero_add,Nat.add_zero,
      show 4*a+i=4*a+3+2*((i-3)/2) by omega]
    apply Y.pairedCount
    intro n r
    rw [Nat.add_assoc (4*a),Nat.add_assoc (4*a) _ 1,h _ (by omega) (by omega),h _ (by omega) (by omega),
      p.twin _ (by omega) (by omega) (by omega)]
    apply and_congr_right
    intro z;have :=p.cap _ z (by omega);omega
  · have a₁:=popDrop (P:=CrestPass.hole a R) (Q:=CrestPass.hole a P) (by omega : 1≤x)
      (by omega : x<a+1) (fun p=>p.1.2 (.inl rfl)) (by
        intro z l u;unfold CrestPass.hole;rw [q _ (by omega)]
        by_cases g:z=x
        · subst z;simp [d]
        simp [g])
    have c₁:=p.holes s;unfold hs at c₁;omega
  intro y
  have ok : ∃ z,m<z ∧ z≤k ∧ 3*a+z≠y ∧ z≠x ∧ z≠j := by
    by_cases e:3*a+k≠y ∧ k≠x ∧ k≠j
    · exact ⟨k,by omega,by omega,e⟩
    by_cases f:3*a+(k-1)≠y ∧ k-1≠x ∧ k-1≠j
    · exact ⟨k-1,by omega,by omega,f⟩
    by_cases g:3*a+(k-2)≠y ∧ k-2≠x ∧ k-2≠j
    · exact ⟨k-2,by omega,by omega,g⟩
    exact ⟨k-3,by omega,by omega,by omega⟩
  obtain ⟨z,l,h,d,b,r⟩:=ok
  exact ⟨z,l,h,d,(q _ (by omega)).mpr ⟨(p.q _ (by omega)).mpr (by omega),b⟩⟩
#print axioms Arc.cross
end
end Screen.DuoPass.FanFifth
