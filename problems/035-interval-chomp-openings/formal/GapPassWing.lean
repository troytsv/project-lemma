import CoastPassParity
import GapPassBlink
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

open DuoPass

structure Wing (a c k n i : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  idx : 4≤i ∧ i+2≤n ∧ i%2=0
  q : ∀ x, x≤a → (P (3*a+x) ↔ x≠1 ∧ x≠i)
  top : ∀ y, P y → y≤4*a ∨ (4*a+k+i<y ∧ y≤5*a)
  par : pop P (4*a+k+i+1) (5*a+1)%2=0

variable (s : Bounds a c k n) (p : Wing a c k n i P)
include s p

theorem Wing.core : Y.Core a c n i (short a P) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  exact ⟨shorten p.f,by omega,by omega,fun t v=>by unfold short;rw [p.q _ (by omega)];omega,
    ⟨by rw [show 4*a=3*a+a by omega];exact (p.q _ (by omega)).mpr (by omega),by omega⟩,
    fun _ p=>p.2⟩

theorem Wing.trim (no : ¬P (5*a)) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let W:Board:=fun y=>P y ∧ 4*a+k+i<y ∧ y<5*a
  have eq : P=augment (short a P) W := by
    funext z;apply propext
    refine ⟨fun w=>?_,fun w=>w.elim (fun h=>h.1) (fun h=>h.1)⟩
    have g : z≠5*a:=by rintro rfl;exact no w
    rcases p.top _ w with h|h
    · exact .inl ⟨w,h⟩
    exact .inr ⟨w,h.1,by omega⟩
  have e:=p.par
  rw [grow _ (by omega),bit0 no,Nat.add_zero] at e
  rw [eq];refine Y.rise s (Wing.core s p) (fun _ h=>h.2) ?_
  rw [popEq (Q:=P) (by intro z l r;exact and_iff_left (by omega))]
  exact e

theorem Wing.center (l : 2≤x) (u : x≤a) (z : P (3*a+x)) :
    ¬goodAt a c off P (3*a+x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have :=(p.q _ u).mp z
  obtain ⟨y,y₁,y₂,d,h⟩:∃ y,n<y ∧ y≤n+2 ∧ x≠y ∧ (x≥k+n → y=n+1):=
    ⟨if x=n+1 then n+2 else n+1,by split <;> omega⟩
  let T:=duo a c P (3*a+x) (3*a+y)
  have w:=(p.q y (by omega)).mpr (by omega)
  apply Answer.reject (y:=3*a+y)
  refine ⟨z,⟨w,by unfold D;omega⟩,?_⟩
  have ft:Room a c (3*a) T:=CrestPass.kept s.toSize p.f (by omega) (by omega)
  have q0:T (3*a):=⟨⟨(p.q 0 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have q1:¬T (3*a+1):=fun q=>((p.q _ (by omega)).mp q.1.1).1 rfl
  have cap (z) (h:T z):z≤4*a:=by
    have :=p.top z h.1.1;have :=h.2;unfold D at this;omega
  have eq (j) (v:j≤a):T (3*a+j) ↔ j≠1 ∧ j≠i ∧ j≠x ∧ j≠y:=by
    unfold T duo cut D;rw [p.q j v];omega
  by_cases mid:x<k+n
  · have d₀:Narrow.even a P := by
      unfold Narrow.even
      rw [Rim.popAdd _ (j:=2) (by omega) (by omega),
        popSingle (x:=1) (by omega) (by omega) (mt (p.q _ (by omega)).mp (by omega)) (by intros;omega),
        popSingle (x:=i) (by omega) (by omega) (mt (p.q _ (by omega)).mp (by omega))
          (by intro z h w t;exact Classical.byContradiction (fun d=>t ((p.q _ (by omega)).mpr (by omega))))]
    obtain ⟨v,h₁,h₂,h₃⟩:∃ j,n+3≤j ∧ j≤k ∧ j≠x:=⟨if x=n+3 then n+4 else n+3,by split <;> omega⟩
    exact Narrow.bareAny (P:=T) s ft q0 cap
      (.inr (by rw [show 4*a=3*a+a by omega,Nat.add_assoc,eq _ (by omega),eq _ (by omega)];omega))
      (Narrow.two (by omega) (by omega) (by omega) (by omega) z w (by omega) d₀ c)
      ⟨v,by omega,h₂,(eq _ (by omega)).mpr (by omega)⟩
  refine Rail.blink (P:=T) (i:=i) s ft q0 q1 cap (by omega) (by omega) (by omega) ?_ ?_
  · intro j l t;rw [eq _ (by omega)];omega
  rw [show 4*a=3*a+a by omega,Nat.add_assoc,eq _ (by omega),eq _ (by omega)];omega

#print axioms Wing.center
#print axioms Wing.trim
end
end Screen.Coast.GapPass
