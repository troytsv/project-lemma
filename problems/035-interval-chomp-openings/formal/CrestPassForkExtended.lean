import CrestPassForkMoreLoss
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


structure Gate (a c k m : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q : ∀ j, j≤k+3 ∨ j=k+m → (P (3*a+j) ↔ j≠k+m)
  d : hs a P%2=0
  cap : ∀ y, P y → 4*a≤y →
    4*a<y ∧ y≠4*a+2 ∧ y≠4*a+k+3 ∧ y<4*a+k+m
  one : P (4*a+1)
  oddX : xs a (k+3) P%2=1
  evenY : tail a k 3 P%2=0

theorem Gate.close (s : Bounds a c k m) (h : Gate a c k m P) (d : Separate a k m P) :
    ∃ x, P x ∧ Safe a c k m (cut a c P x) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  have :=h.oddX;unfold xs at this
  obtain ⟨x,l,u,p,w⟩:=endPt (P:=P) (l:=4*a+1) (r:=4*a+(k+3)) (by omega)
  let R:=cut a c P x
  have miss (y) (g : x≤y) (v : y<4*a+(k+3)) : ¬R y := by
    by_cases a' : x=y
    · subst y;exact fun p=>p.2 (.inl rfl)
    exact fun p=>w y (by omega) v p.1
  have full : pop R (4*a+1) (4*a+(k+3))%2=0 := by
    have b:=popDrop (Q:=R) l u p (by intro j l u;unfold R cut;apply and_congr_right;intro _;unfold D;omega)
    omega
  have matchY (j) (v : 1≤j) (_b : j≤m) : tail a k j R=tail a k j P ∨ j=1 := by
    by_cases e : j=1
    · exact .inr e
    left;apply popEq;intro y l u;unfold R cut;apply and_iff_left;unfold D;omega
  have cap (y) (t : R y) (l' : 4*a≤y) :
      4*a<y ∧ (y≤4*a+k+1 ∨ 4*a+k+3<y ∧ y<4*a+k+m) := by
    have :=h.cap _ t.1 l'
    have g0 : y≠4*a+k+2:=by intro e;exact miss y (by omega) (by omega) t
    omega
  refine ⟨_,p,⟨h.f.toReady.keep s.toSize (by omega),fun y l u=>⟨h.f.haveAt _ l u,by unfold D;omega⟩⟩,
    ?_,?_,cap,?_,?_,?_⟩
  · intro j l;rw [cut,h.q _ l];apply and_iff_left;unfold D;omega
  · rw [extra (by omega)];exact h.d
  · rw [Rim.popAdd _ (j:=4*a+(k+2)) (by omega) (by omega),
      pop0 (l:=4*a+(k+2)) (by intro j l u p;have :=cap _ p (by omega);omega),Nat.add_zero] at full
    exact full
  · change tail a k 3 R%2=0
    rw [(matchY 3 (by omega) (by omega)).resolve_right (by omega)];exact h.evenY
  intro j j₀ j₁
  by_cases g : x<4*a+j
  · left
    rw [Rim.popAdd _ (j:=4*a+j) (by omega) (by omega),
      pop0 (l:=4*a+j) (by intro t l u;exact miss t (by omega) u),Nat.add_zero] at full
    exact full
  rcases d _ j₀ j₁ with y|y
  · left;unfold xs
    rw [popEq (Q:=P) (by intro t l u;unfold cut;apply and_iff_left;unfold D;omega)]
    exact y
  by_cases a' : j=1
  · left;subst j;unfold xs;rw [pop0 (by intros;omega)]
  right
  change tail a k j R%2=0
  rw [(matchY j j₀ j₁).resolve_right a'];exact y

theorem Gate.split (s : Bounds a c k m) (h : Gate a c k m P)
    (g : ¬Separate a k m P) : ∃ i, P (3*a+i) ∧ Forked a c k m i (cut a c P (3*a+i)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  obtain ⟨i,l,u,x,y⟩ : ∃ i, 1≤i ∧ i≤m ∧ xs a i P%2=1 ∧ tail a k i P%2=1 := by
    apply Classical.byContradiction;intro t;apply g;intro i l u
    by_cases v : xs a i P%2=0
    · exact .inl v
    right;apply Classical.byContradiction;intro u';exact t ⟨i,l,u,by omega,by omega⟩
  have z : i≠1 := by
    intro t;subst i;unfold xs at x;rw [pop0 (by intros;omega)] at x;omega
  have b : 4≤i := by
    apply Nat.le_of_not_gt;intro v
    have e : tail a k i P=tail a k 3 P := by
      unfold tail
      rw [Rim.popAdd _ (j:=4*a+k+3+1) (by omega) (by omega),
        pop0 (by intro t l u p;have :=h.cap _ p (by omega);omega),Nat.zero_add]
    rw [e] at y
    have :=h.evenY;omega
  refine ⟨_,(h.q i (by omega)).mpr (by omega),
    ⟨h.f.toReady.keep s.toSize (by omega),fun j l u=>⟨h.f.haveAt _ l u,by unfold D;omega⟩⟩,
    b,u,?_,?_,?_,⟨h.one,by unfold D;omega⟩,?_,?_⟩
  · intro j l;rw [cut,h.q _ l];unfold D;omega
  · rw [dual s ((h.q i (by omega)).mpr (by omega)) (by omega) (by omega)];have :=h.d;omega
  · intro z p l;have :=h.cap _ p.1 l;have :=p.2;unfold D at this;omega
  · unfold xs;rw [popEq (Q:=P) (by intro j l u;unfold cut;apply and_iff_left;unfold D;omega)]
    exact x
  rw [leftTail s P l u];exact y

theorem Gate.win (s : Bounds a c k m) (h : Gate a c k m P) : ¬Loss a c off P := by
  intro g
  by_cases e : Separate a k m P
  · obtain ⟨x,p,z⟩:=h.close s e;exact (Interval.recursion.mp g).2 ⟨_,p,z.loss s⟩
  obtain ⟨i,p,z⟩:=h.split s e;exact (Interval.recursion.mp g).2 ⟨_,p,z.loss s⟩

#print axioms Gate.win
end Fork.More

theorem Fork.extended (s : Bounds a c k m) (f : Room a c (3*a) P)
    (q : ∀ j, j≤k+3 → P (3*a+j)) (hm : ¬P (3*a+(k+m))) (d : hs a P%2=0)
    (cap : ∀ y, P y → 4*a≤y → 4*a<y ∧ y≠4*a+2 ∧ y≠4*a+k+3 ∧ y<4*a+k+m)
    (one : P (4*a+1)) (oddX : Fork.xs a (k+3) P%2=1) (evenY : Fork.tail a k 3 P%2=0) :
    ¬Loss a c off P := by
  have :=s.l
  apply Fork.More.Gate.win s
  refine ⟨f,?_,d,cap,one,oddX,evenY⟩
  intro j u
  constructor
  · intro p e;subst j;exact hm p
  intro b;exact q _ (by omega)

#print axioms Fork.extended

end
end Screen.DuoPass.FifthHigh
