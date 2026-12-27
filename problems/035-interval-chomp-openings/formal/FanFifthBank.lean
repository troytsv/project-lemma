import FanFifthCalm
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

structure Bank (a c k m i j : Nat) (P : Board) : Prop where
  keys : i=4 ∨ i=m-3
  l : 2≤j
  u : j<i
  f : Room a c (3*a) P
  q : ∀ z, z<a → (P (3*a+z) ↔ z≠1 ∧ z≠i ∧ z≠j ∧ (z<k+m-1 ∨ z=k+m-1 ∧ P (4*a)))
  t : tailOnly a k m i P
  e : pop P (4*a+k+i+1) (4*a+k+m)%2=0

theorem pairPop {l u : Nat} (p : l≤i) (q : i<u) (r : l≤j) (s : j<u)
    (d : i≠j) (z : ∀ v, l≤v → v<u → (P v ↔ v≠i ∧ v≠j)) : pop P l u+2=u-l := by
  let R:Board:=fun x=>x≠i
  have h:=popDrop (P:=R) (Q:=P) r s (show R j from Ne.symm d) z
  have g:=popDrop (P:=fun _=>True) (Q:=R) p q trivial (by intro;intros;simp [R])
  rw [popfull (P:=fun _=>True) (by intros;trivial)] at g;omega

theorem Bank.even (s : Bounds a c k m) (p : Bank a c k m i j P)
    (same : ∀ z, 2≤z → z≤m-3 → (Q (3*a+z) ↔ P (3*a+z))) :
    pop Q (3*a+2) (3*a+(m-3)+1)%2=0 := by
  have :=s.l;have :=s.w;have :=s.e;have :=s.sum;have :=s.offset
  have :=p.l;have :=p.u;have :=p.keys
  have g : pop Q (3*a+2) (3*a+(m-3)+1)+2=3*a+(m-3)+1-(3*a+2) := by
    refine pairPop (i:=3*a+i) (j:=3*a+j) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    intro v b t;obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤v)
    rw [same _ (by omega) (by omega),p.q _ (by omega)];omega
  omega

theorem Bank.q0 (s : Bounds a c k m) (p : Bank a c k m i j P) : P (3*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=p.l;have :=p.u
  exact (p.q 0 (by omega)).mpr (by omega)

theorem Bank.short (s : Bounds a c k m) (p : Bank a c k m i j P) :
    Loss a c off (GapPass.short a P) := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
  have f:=GapPass.shorten p.f
  have q (z) (h:z<a) : GapPass.short a P (3*a+z) ↔
      z≠1 ∧ z≠i ∧ z≠j ∧ (z<k+m-1 ∨ z=k+m-1 ∧ P (4*a)) := by
    unfold GapPass.short;rw [and_iff_left (by omega),p.q _ h]
  refine Levee.quiet s ?_ (f.haveAt _ (by omega) (by omega)) ?_ (p.even s (by
    intro z l u;exact and_iff_left (by omega)))
  · refine ⟨f.toReady,fun _ h=>h.2,fun _ _=>f.haveAt _ (by omega) (by omega),
      ⟨p.q0 s,by omega⟩,?_,?_,?_,?_,?_,by omega⟩
    · rw [q _ (by omega)];omega
    · intro z l u;rw [q _ (by omega)];omega
    · intro z l u;rw [q _ (by omega)];omega
    · rw [q _ (by omega)];omega
    apply pop0;intro z l u h;exact h ((q _ (by omega)).mpr (by omega))
  rw [q _ (by omega),show k+(m-1)=k+m-1 by omega];unfold GapPass.short;by_cases g:P (4*a) <;> simp [g] <;> omega

end
end Screen.DuoPass.FanFifth
