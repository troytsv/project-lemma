import CrestPassDawnLane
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
namespace Dawn


theorem third (s : Bounds a c k m) (h : Desk a c 1 P)
    (l : m<i) (u : i≤k) : Answer a c P (3*a+i) (3*a+3) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have z:=lane s h (by omega : 2≤3) (by omega) (by omega : 3<i) (by omega)
  refine h.f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
    (midV s z.toRail ?_ l u z.low)
  intro x q;apply Nat.le_of_not_gt;intro b
  have :=z.top _ q (by omega)
  exact q.1.2 (by unfold D;omega)

theorem plain (s : Bounds a c k m) (h : Desk a c 1 P)
    (e : pop P (4*a+k+3) (5*a)%2=0) : Answer a c P (3*a+2) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=duo a c P (3*a+2) (4*a+1)
  have f : Room a c (3*a) P:=⟨h.f.toReady,fun x l u=>h.f.haveAt _ l (by omega)⟩
  have p : P (4*a+1):=(h.small _ (by omega)).mpr rfl
  have top (j) (q : R (4*a+j)) : j<a ∧ k+2<j := by
    have :=h.stop _ q.1.1;have d:=q.1.2;have v:=q.2;unfold D at d v
    by_cases l : j<3
    · have :=(h.small j l).mp q.1.1;omega
    omega
  refine ⟨h.f.haveAt _ (by omega) (by omega),⟨p,by unfold D;omega⟩,
    Solo.loss s.toSize s.e s.l s.w (i:=2)
    ⟨kept s.toSize f (by omega) (by omega),.inl rfl,?_,?_,?_⟩⟩
  · intro j l;rw [duo_eq,and_iff_right (h.f.haveAt _ (by omega) (by omega))]
    unfold Gone D;omega
  · intro j p;have :=top _ p;omega
  rw [Rim.popAdd _ (j:=4*a+k+3) (by omega) (by omega),pop0 (by
    intro x l u q;obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le l;have :=top j q;omega)]
  rw [popEq (Q:=P) (by intro x l u;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
  simpa only [Nat.zero_add] using e

theorem second (s : Bounds a c k m) (g : EvenY a c k m)
    (t : Last a c k m) (h : Desk a c 1 P) (flag : Flag a k P) :
    ¬goodAt a c off P (3*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  by_cases d : pop P (4*a+k+3) (5*a)%2=0
  · exact (plain s h d).reject
  have p:=flag.resolve_right d
  rw [Rim.popAdd _ (j:=4*a+k+3+1) (by omega) (by omega),
    popSingle (by omega) (by omega) p (by intro i z w _;omega)] at d
  have z:=lane s h (by omega : 2≤2) (by omega) (by omega : 2<3) (by omega)
  refine (Answer.flip (h.f.pairOn (by omega : 2*a≤3*a+3) (by omega)
    (by omega : 2*a≤3*a+2) (by omega) (by unfold D;omega)
    (even23 s g t z.toRail z.hsOdd
      (fun j l u=>(z.low _ (by omega) (by omega)).mpr (by omega))
      (fun p=>p.2 (.inl rfl)) (fun p=>p.1.2 (.inl rfl))
      (fun j l u=>(z.low _ (by omega) (by omega)).mpr (by omega))
      ((z.low _ (by omega) (by omega)).mpr (by omega)) ?_)) (by unfold D;omega)).reject
  rw [laneTail s (by omega) (by omega) (by omega)];omega

theorem left (s : Bounds a c k m) (g : EvenY a c k m)
    (t : Last a c k m) (v : Last3 a c k m) (h : Desk a c 1 P)
    (flag : Flag a k P) (l : 1≤i) (u : i≤k) : ¬goodAt a c off P (3*a+i) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  by_cases b : i=1
  · subst i
    have f : Room a c (3*a) (cut a c P (3*a+1)):=⟨h.f.toReady.keep s.toSize (by omega),
      fun x l u=>⟨h.f.haveAt _ l (by omega),by unfold D;omega⟩⟩
    have q (j) (b : j<a) (d : j≠1) : cut a c P (3*a+1) (3*a+j) :=
      ⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩
    rintro ⟨_,z⟩
    exact (Interval.recursion.mp z).2 ⟨_,down s f ⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩
      (fun p=>p.2 (.inl rfl)) (iff_of_true (q _ (by omega) (by omega)) (q _ (by omega) (by omega)))
      (fun j l u=>q _ (by omega) (by omega)) (q _ (by omega) (by omega))
      (by intro x p l;have :=p.2;unfold D at this;by_cases r : x=4*a
          · subst x;have :=(h.small 0 (by omega)).mp p.1;omega
          omega)⟩
  by_cases b : i=2
  · subst i;exact second s g t h flag
  by_cases b : i=3
  · subst i;exact ((third s h (i:=m+1) (by omega) (by omega)).flip (by unfold D;omega)).reject
  by_cases r : m<i
  · exact (third s h r u).reject
  by_cases f : pop P (4*a+k+i+1) (5*a)%2=0
  · have z:=lane s h (by omega : 2≤3) (by omega) (by omega : 3<i) (by omega)
    exact (h.f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
      (lane3 s g t v z (by omega) (by omega)
        (by rw [laneTail s (by omega) (by omega) (by omega)];exact f))).reject
  have z:=lane s h (by omega : 2≤2) (by omega) (by omega : 2<i) (by omega)
  exact (h.f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
    (lane2 s g t z (by omega) (by omega)
      (by rw [laneTail s (by omega) (by omega) (by omega)];omega))).reject

#print axioms left
end Dawn

end
end Screen.DuoPass.FifthHigh
