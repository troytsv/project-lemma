import CrestPassForkLong
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
namespace Fork
open Dawn


def tail (a k j : Nat) (P : Board) := pop P (4*a+k+j+1) (5*a)
def Separate (a k m : Nat) (P : Board) := ∀ j, 1≤j → j≤m →
  xs a j P%2=0 ∨ tail a k j P%2=0

structure Safe (a c k m : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q : ∀ j, j<a → (P (3*a+j) ↔ j≠k+m)
  cap : ∀ y, P y → 4*a≤y → 4*a<y ∧ (y≤4*a+k+1 ∨ 4*a+k+3<y ∧ y<4*a+k+m)
  evenX : xs a (k+2) P%2=0
  evenY : tail a k 3 P%2=0
  sep : Separate a k m P

theorem Safe.holes (s : Bounds a c k m) (h : Safe a c k m P) : hs a P%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  unfold hs
  rw [grow _ (by omega),bit1 (show hole a P a by intro p;have :=h.cap _ p (by omega);omega),
    popSingle (x:=k+m) (by omega) (by omega)
      (fun p=>((h.q _ (by omega)).mp p) rfl)
      (by intro j l u p;rw [CrestPass.hole,h.q j u] at p;omega)]

theorem Safe.raise (s : Bounds a c k m) (h : Safe a c k m P)
    (l : k+2<i) (u : i<k+m) : Answer a c P (3*a+i) (3*a+(k+2)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  let R:=duo a c P (3*a+i) (3*a+(k+2))
  have q (j) (u : j<a) : R (3*a+j) ↔ j≠k+m ∧ j≠i ∧ j≠k+2 := by
    unfold R;rw [duo_eq,h.q _ u];unfold Gone D;omega
  have p:=(h.q i (by omega)).mpr (by omega)
  have t : cut a c P (3*a+i) (3*a+(k+2)) := ⟨(h.q _ (by omega)).mpr (by omega),by unfold D;omega⟩
  refine ⟨p,t,long (P:=R) s (kept s.toSize h.f (by omega) (by omega))
    ((q 0 (by omega)).mpr (by omega)) ((q _ (by omega)).mpr (by omega))
    ((q _ (by omega)).mpr (by omega)) (fun j l u=>(q _ (by omega)).mpr (by omega))
    (by rw [q _ (by omega)];omega) (by intro p;have :=h.cap _ p.1.1 (by omega);omega) ?_ ?_ ?_⟩
  · intro y p;have :=h.cap _ p.1.1;have :=p.2;unfold D at this;omega
  · unfold xs
    rw [popEq (Q:=P) (by intro y l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    exact h.evenX
  unfold R duo;rw [dual s t (by omega) (by omega),dual s p (by omega) (by omega)];have :=h.holes s;omega

theorem Safe.either (s : Bounds a c k m) (h : Safe a c k m P)
    (l : 2≤i) (u : i≤k+2) (g : i≤m → tail a k i P%2=0) :
    Answer a c P (3*a+i) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  let R:=duo a c P (3*a+i) (3*a+1)
  have q (j) (u : j<a) : R (3*a+j) ↔ j≠k+m ∧ j≠i ∧ j≠1 := by
    unfold R;rw [duo_eq,h.q _ u];unfold Gone D;omega
  have p:=(h.q i (by omega)).mpr (by omega)
  have t : cut a c P (3*a+i) (3*a+1) := ⟨(h.q _ (by omega)).mpr (by omega),by unfold D;omega⟩
  have f:=kept s.toSize h.f (x:=3*a+i) (y:=3*a+1) (by omega) (by omega)
  have q0 : R (3*a):=(q 0 (by omega)).mpr (by omega)
  have cap (x) (p : R x) (b : 4*a<x) : 4*a+k+3<x ∧ x<4*a+k+m := by
    have :=h.cap _ p.1.1 (by omega);have :=p.2;unfold D at this;omega
  have same : R (4*a) ↔ R (3*a+(k+m)) :=
    iff_of_false (by intro p;have :=h.cap _ p.1.1 (by omega);omega) (by rw [q _ (by omega)];omega)
  have d : hs a R%2=0 := by
    unfold R duo;rw [dual s t (by omega) (by omega),dual s p (by omega) (by omega)]
    have :=h.holes s;omega
  refine ⟨p,t,?_⟩
  by_cases v : i≤m
  · refine paired (P:=R) s f q0 (by rw [q _ (by omega)];omega)
      (fun j l u=>(q _ (by omega)).mpr (by omega))
      (by intro x p l;have :=cap _ p l;omega) d ?_ same
      (by intro p;have :=cap _ p (by omega);omega)
    rw [Rim.popAdd _ (j:=4*a+k+i+1) (by omega) (by omega),pop0 (by
      intro x l u p;exact p.1.2 (by unfold D;omega)),Nat.zero_add,
      popEq (Q:=P) (by intro x l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    exact g v
  refine Narrow.bare (P:=R) s f q0 ?_ (.inr (by rw [Nat.add_assoc];exact same)) d ?_
  · intro x p;apply Nat.le_of_not_gt;intro b
    have :=cap _ p b;exact p.1.2 (by unfold D;omega)
  exact maxTwo (i:=i) (j:=i) (by intro j l u p;rw [CrestPass.hole,q _ (by omega)] at p;omega)

#print axioms Safe.raise
#print axioms Safe.either
end Fork

end
end Screen.DuoPass.FifthHigh
