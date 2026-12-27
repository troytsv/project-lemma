import CrestPassDawnNext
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


theorem guardLate (s : Bounds a c k m) (f : Room a c (3*a) P)
    (zero : P (3*a)) (cap : ∀ x, P x → x<4*a)
    (l : m-1≤i) (u : i≤m) (q : ∀ j, 1≤j → j<a → (P (3*a+j) ↔ j≠1 ∧ j≠3 ∧ j≠i)) :
    ¬ Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have v : pop (hole a P) (m+1) (k+1)=0 := by
    apply pop0;intro j l u p;exact p ((q _ (by omega) (by omega)).mpr (by omega))
  refine readFail s.toSize s.e (by omega) f zero (fun _ p=>Nat.le_of_lt (cap _ p)) (by omega) ?_
  intro n r b d _
  have j (x) (l : 1≤x) (u : x≤m) : joint a k P x=⟨ink P (3*a+x),true,true,true⟩ := by
    rw [joint,onB.mpr (f.haveAt (2*a+x) (by omega) (by omega)),
      onB.mpr (f.haveAt (2*a+k+x) (by omega) (by omega)),Nat.add_assoc,
      onB.mpr ((q (k+x) (by omega) (by omega)).mpr (by omega))]
  have y (x) (g : 4≤x ∧ x≠i ∨ x=2) (u : x≤m) : joint a k P x=solid := by
    rw [j _ (by omega) u,onB.mpr ((q x (by omega) (by omega)).mpr (by omega))];rfl
  have z (x) (g : x=1 ∨ x=3 ∨ x=i) : joint a k P x=behindH := by
    rw [j _ (by omega) (by omega),offB.mpr (show ¬P (3*a+x) by
      rw [q _ (by omega) (by omega)];omega)];rfl
  rw [v] at d
  simp [rim] at d;subst r
  rw [offB.mpr (show ¬P (4*a) from fun p=>Nat.lt_irrefl _ (cap _ p)),header,b]
  have e : openAt (joint a k P m) (joint a k P (3+2*n+2)) (joint a k P (3+2*n+1)) 7=216 := by
    by_cases g : i=m
    · rw [z _ (by omega),y _ (by omega) (by omega),y _ (by omega) (by omega)]
      decide +kernel
    rw [y _ (by omega) (by omega),z _ (by omega),y _ (by omega) (by omega)]
    decide +kernel
  rw [e]
  exact readV n (fun j l u=>y _ (by omega) (by omega)) (z _ (by omega)) (y _ (by omega) (by omega)) (z _ (by omega))

def Late (a i : Nat) (P : Board) := ∀ j, 1≤j → j<a → (P (3*a+j) ↔ j≠3 ∧ j≠i)

theorem stop3 (s : Bounds a c k m) (h : Rail a c k P)
    (l : 4≤i) (u : i≤m) (q : Late a i P) (v : ys a k P%2=0) :
    ¬goodAt a c off P (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=cut a c P (3*a+1)
  have f : Room a c (3*a) R:=⟨h.f.toReady.keep s.toSize (by omega),
    fun x l u=>⟨h.f.haveAt _ l u,by unfold D;omega⟩⟩
  have z : R (3*a):=⟨h.q0,by unfold D;omega⟩
  have top (x) (p : R x) (t : 4*a≤x) : 4*a+k<x := by
    have :=h.top _ p.1 t;have :=p.2;unfold D at this;omega
  rintro ⟨_,b⟩
  by_cases w : i≤m-2
  · refine (Interval.recursion.mp b).2 ⟨_,downNext s f z (fun p=>p.2 (.inl rfl))
      ⟨(q _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩
      (fun p=>((q _ (by omega) (by omega)).mp p.1).1 rfl)
      l w ?_ ⟨(q _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩ top⟩
    intro j l u;unfold cut;rw [q _ (by omega) (by omega)];unfold D;omega
  have cap (x) (p : R x) : x<4*a := by
    apply Nat.lt_of_not_ge;intro b
    have t:=top _ p b;have p':=h.top _ p.1 b
    have z : ∀ y, P y → 4*a+k<y → y<5*a → y=4*a+k+m := by
      intro y d r e
      apply Classical.byContradiction;intro g
      exact ((q _ (by omega) (by omega)).mp
        (h.link s d r e (i:=i) (by omega) (by omega) (by omega) (by omega))).2 rfl
    obtain ⟨y,g,r,e,w⟩:=popOther (by omega : 4*a+k+1≤x) (by omega : x<5*a) p.1 v
    exact w ((z _ e (by omega) r).trans (z _ p.1 t (by omega)).symm)
  exact guardLate s f z cap (by omega : m-1≤i) u (by
    intro j l u;unfold R cut;rw [q _ l u];unfold D;omega) b

#print axioms stop3
end Dawn

end
end Screen.DuoPass.FifthHigh
