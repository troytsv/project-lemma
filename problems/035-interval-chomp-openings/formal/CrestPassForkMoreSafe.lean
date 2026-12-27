import CrestPassForkMore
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
namespace Fork.More
open Dawn


theorem Forked.stay (s : Bounds a c k m) (h : Forked a c k m i P) (l : 2≤j) (u : j<a)
    (p : P (3*a+j)) (e : ys a k (cut a c P (3*a+j))%2=0) :
    Answer a c P (3*a+j) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.hi;have :=h.lo
  have ij : i<j := by
    apply Nat.lt_of_not_ge;intro d
    have eq : ys a k (cut a c P (3*a+j))=ys a k P := by
      apply popEq;intro x l u;apply and_iff_left_of_imp;intro p
      have :=h.cap _ p (by omega);unfold D;omega
    rw [eq] at e;have :=h.oddY;omega
  let R:=duo a c P (3*a+j) (4*a+1)
  have q (t) (l : t≤k+3 ∨ t=k+m) : R (3*a+t) ↔ t≠i ∧ t≠k+m ∧ t≠j := by
    unfold R;rw [duo_eq,h.q t l];unfold Gone D;omega
  have v : hs a R%2=0 := by
    unfold R duo;rw [extra (by omega),dual s p (by omega) u];have :=h.d;omega
  have e' : pop R (4*a+2) (4*a+m+1)%2=0 := by
    have y:=h.leftOdd s
    rw [Rim.popAdd _ (j:=4*a+2) (by omega) (by omega),
      popSingle (by omega) (by omega) h.one (by intro j l u p;omega)] at y
    rw [popEq (Q:=P) (by
      intro x l u;unfold R;rw [duo_eq];apply and_iff_left_of_imp;intro p
      have :=h.cap _ p (by omega);unfold Gone D;omega)]
    omega
  have f:=kept s.toSize h.f (x:=3*a+j) (y:=4*a+1) (by omega) (by omega)
  have q0 : R (3*a):=⟨⟨(h.q 0 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have q1 : R (3*a+1):=(q _ (by omega)).mpr (by omega)
  refine ⟨p,⟨h.one,by unfold D;omega⟩,?_⟩
  by_cases g : m<j ∧ j≤k
  · refine xEven (P:=R) s f q0 q1 ?_ e' v ?_
    · intro y r;have :=h.cap _ r.1.1;have u:=r.1.2;have :=r.2;unfold D at this u;omega
    exact maxTwo (i:=j) (j:=j) (by intro t l u p;rw [CrestPass.hole,q _ (by omega)] at p;omega)
  refine bothEven (P:=R) s f q0 q1 ?_ ?_ e' ?_ v (fun x l u=>(q _ (by omega)).mpr (by omega))
    ⟨i,by omega,by omega,by rw [q _ (by omega)];omega⟩
  · exact iff_of_false (by intro p;have :=h.cap _ p.1.1 (by omega);omega)
      (by rw [Nat.add_assoc,q _ (by omega)];omega)
  · intro y r;have :=h.cap _ r.1.1;have :=r.2;unfold D at this;omega
  rw [popEq (Q:=cut a c P (3*a+j)) (by
    intro x l u;unfold R duo;exact and_iff_left (by unfold D;omega))];exact e

theorem Forked.loss (s : Bounds a c k m) (h : Forked a c k m i P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.hi;have :=h.lo
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,d⟩
  by_cases b : x≤3*a
  · exact allLow s h.f ((h.q 0 (by omega)).mpr (by omega))
      ((h.q _ (by omega)).mpr (by omega)) ((h.q _ (by omega)).mpr (by omega))
      x b ⟨p,d⟩
  by_cases l : 4*a≤x
  · rcases h.cap _ p l with q|q
    · exact (h.yes s (by omega) (by omega) p).reject ⟨p,d⟩
    exact ((h.pair s (by omega) p).flip (by unfold D;omega)).reject ⟨p,d⟩
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  by_cases q : j=1
  · subst j
    have y:=h.oddY;unfold ys at y
    obtain ⟨z,l,u,q⟩:=popPoint (P:=P) (l:=4*a+k+1) (r:=5*a) (by omega)
    exact (h.pair s (by omega) q).reject ⟨p,d⟩
  by_cases e : ys a k (cut a c P (3*a+j))%2=0
  · exact (h.stay s (by omega) (by omega) p e).reject ⟨p,d⟩
  exact (h.pass s (by omega) (by omega) p (by omega)).reject ⟨p,d⟩

#print axioms Forked.loss

structure Safe (a c k m : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q : ∀ j, j≤k+3 ∨ j=k+m → (P (3*a+j) ↔ j≠k+m)
  d : hs a P%2=0
  cap : ∀ y, P y → 4*a≤y → 4*a<y ∧ (y≤4*a+k+1 ∨ 4*a+k+3<y ∧ y<4*a+k+m)
  evenX : xs a (k+2) P%2=0
  evenY : tail a k 3 P%2=0
  sep : Separate a k m P

theorem Safe.raise (s : Bounds a c k m) (h : Safe a c k m P)
    (l : k+2<i) (u : i<k+m) (p : P (3*a+i)) : Answer a c P (3*a+i) (3*a+(k+2)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  let R:=duo a c P (3*a+i) (3*a+(k+2))
  have q (j) (u : j≤k+3 ∨ j=k+m) : R (3*a+j) ↔ j≠k+m ∧ j≠i ∧ j≠k+2 := by
    unfold R;rw [duo_eq,h.q _ u];unfold Gone D;omega
  have t : cut a c P (3*a+i) (3*a+(k+2)) := ⟨(h.q _ (by omega)).mpr (by omega),by unfold D;omega⟩
  refine ⟨p,t,long (P:=R) s (kept s.toSize h.f (by omega) (by omega))
    ((q 0 (by omega)).mpr (by omega)) ((q _ (by omega)).mpr (by omega))
    ((q _ (by omega)).mpr (by omega)) (fun j l u=>(q _ (by omega)).mpr (by omega))
    (by rw [q _ (by omega)];omega) (by intro p;have :=h.cap _ p.1.1 (by omega);omega) ?_ ?_ ?_⟩
  · intro y p;have :=h.cap _ p.1.1;have :=p.2;unfold D at this;omega
  · unfold xs
    rw [popEq (Q:=P) (by intro y l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    exact h.evenX
  unfold R duo;rw [dual s t (by omega) (by omega),dual s p (by omega) (by omega)];have :=h.d;omega

theorem Safe.either (s : Bounds a c k m) (h : Safe a c k m P)
    (l : 2≤i) (u : i≤k+2) (g : i≤m → tail a k i P%2=0) :
    Answer a c P (3*a+i) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  let R:=duo a c P (3*a+i) (3*a+1)
  have q (j) (u : j≤k+3 ∨ j=k+m) : R (3*a+j) ↔ j≠k+m ∧ j≠i ∧ j≠1 := by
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
    have :=h.d;omega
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
end Fork.More

end
end Screen.DuoPass.FifthHigh
