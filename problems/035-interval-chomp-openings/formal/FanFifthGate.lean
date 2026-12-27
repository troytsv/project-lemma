import FanFifthRead
import GapPassLift
import CoastPassShelf
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
variable {F : Board}

structure Gate (a c k m : Nat) (F P : Board) : Prop where
  f : Room a c (3*a) P
  clear : ∀ z, z≤2 → ¬F z
  one : ∃ j, ∀ z, m<z → z≤k → F z → z=j
  par : pop F 2 (k+m-2)%2=0
  q : ∀ z, z<a → (P (3*a+z) ↔ ¬F z ∧ z<k+m-2 ∨ z=k+m-1 ∧ P (4*a))
  b : ∀ z, P z → z<4*a+m
  e : pop P (4*a+1) (4*a+m)%2=0

theorem Gate.small (s : Bounds a c k m) (w : Gate a c k m F P) (l:x≤2) : P (3*a+x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  exact (w.q _ (by omega)).mpr (.inl ⟨w.clear _ l,by omega⟩)

theorem Gate.top (s : Bounds a c k m) (w : Gate a c k m F P) :
    Loss a c off (GapPass.short a P) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  obtain ⟨j,h⟩:=w.one
  have q (z) (l:z<a) : GapPass.short a P (3*a+z) ↔
      ¬F z ∧ z<k+m-2 ∨ z=k+m-1 ∧ P (4*a) := by
    unfold GapPass.short;rw [and_iff_left (by omega),w.q z l]
  refine cycleBoard s (GapPass.shorten w.f) ⟨w.small (x:=0) s (by omega),by omega⟩ (fun _ v=>v.2)
    (mt (q _ (by omega)).mp (by omega)) (mt (q _ (by omega)).mp (by omega)) ?_
    (maxTwo (i:=j) (j:=j) ?_) ?_
  · rw [q _ (by omega)];unfold GapPass.short;simp [show ¬k+m-1<k+m-2 by omega]
  · intro z g t r;apply Or.inl;apply h _ (by omega) (by omega)
    exact Classical.byContradiction fun y=>r ((q _ (by omega)).mpr (.inl ⟨y,by omega⟩))
  rw [onB.mpr (show GapPass.short a P (3*a+1) from ⟨w.small s (by omega),by omega⟩),
    popEq (Q:=F)]
  · have :=w.par;rw [Bool.toNat_true];omega
  intro z g t;unfold CrestPass.hole;rw [q _ (by omega)]
  simp [t,show z≠k+m-1 by omega]

theorem Gate.lowMove (s : Bounds a c k m) (w : Gate a c k m F P) (l:x≤3*a) :
    ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  by_cases b : x≤2*a+k ∨ x=3*a
  · exact Narrow.lowD s w.f (w.small (x:=0) s (by omega)) (w.small s (by omega)) x b
  have eq : cut a c P x=cut a c (GapPass.short a P) x := by
    funext z;apply propext;unfold cut GapPass.short D
    exact ⟨fun v=>⟨⟨v.1,by have :=w.b z v.1;omega⟩,v.2⟩,fun v=>⟨v.1.1,v.2⟩⟩
  rintro ⟨v,r⟩
  rw [eq] at r;exact (recursion.mp (w.top s)).2 ⟨_,⟨v,by omega⟩,r⟩

theorem Gate.reply (s : Bounds a c k m) (w : Gate a c k m F P) (l:2≤x) (u:x<k+m-2)
    (v:P (3*a+x)) : Answer a c P (3*a+x) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  obtain ⟨j,h⟩:=w.one
  have no:=((w.q x (by omega)).mp v).resolve_right (by omega)
  let R:=duo a c P (3*a+x) (3*a+1)
  have q (z) (l:z<a) : R (3*a+z) ↔
      (¬F z ∧ z<k+m-2 ∨ z=k+m-1 ∧ P (4*a)) ∧ z≠x ∧ z≠1 := by
    unfold R duo cut D;rw [w.q z l];exact and_assoc.trans (and_congr_right fun _=>by omega)
  refine ⟨v,⟨w.small s (by omega),by unfold D;omega⟩,cycleBoard (P:=R) s
    (kept s.toSize w.f (by omega) (by omega)) ⟨⟨w.small (x:=0) s (by omega),by unfold D;omega⟩,by unfold D;omega⟩ ?_
    (mt (q _ (by omega)).mp (by omega)) (mt (q _ (by omega)).mp (by omega)) ?_
    (maxTwo (i:=j) (j:=x) ?_) ?_⟩
  · intro z r;have :=w.b _ r.1.1;have d:=r.2;unfold D at d;omega
  · rw [q _ (by omega)];simp only [show ¬k+m-1<k+m-2 by omega,and_false,false_or,true_and]
    unfold R duo cut D;by_cases v:P (4*a) <;> simp [v] <;> omega
  · intro z g t r;by_cases b:z=x
    · exact .inr b
    apply Or.inl;apply h _ (by omega) (by omega)
    exact Classical.byContradiction fun y=>r ((q _ (by omega)).mpr ⟨.inl ⟨y,by omega⟩,by omega⟩)
  have d:=popDrop (P:=CrestPass.hole a R) (Q:=F) (l:=2) (r:=k+m-2) l u (by
    intro p;exact p.1.2 (.inl rfl)) (by
      intro z g t;unfold CrestPass.hole;rw [q _ (by omega)]
      by_cases b:z=x
      · subst z;simp [no.1]
      simp [t,show z≠k+m-1 by omega,b,show z≠1 by omega])
  rw [offB.mpr (mt (q 1 (by omega)).mp (by omega)),Bool.toNat_false]
  have :=w.par;omega

#print axioms Gate.reply
end
end Screen.DuoPass.FanFifth
