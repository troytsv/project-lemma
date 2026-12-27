import CrestPassMidHigh
import CrestPassForkStand
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000
open FifthHigh Narrow FifthHigh.Dawn
namespace Slant
open FifthHigh.Fork

structure Frame (a c k m : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q : ∀ j, j<a → (P (3*a+j) ↔ j≠k+m)
  cap : ∀ y, P y → 4*a≤y → 4*a<y ∧ y<4*a+k+m
  sum : pop P (4*a+1) (5*a)%2=0
  evenX : xs a m P%2=0
  evenY : Fork.tail a k 2 P%2=0
  sep : Separate a k m P

theorem Frame.holes (s : Bounds a c k m) (h : Frame a c k m P) : hs a P%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  unfold hs
  rw [grow _ (by omega),bit1 (show hole a P a by intro p;have :=h.cap _ p (by omega);omega),
    popSingle (x:=k+m) (by omega) (by omega)
      (fun p=>((h.q _ (by omega)).mp p) rfl)
      (by intro j l u p;rw [CrestPass.hole,h.q j u] at p;omega)]

theorem Frame.either (s : Bounds a c k m) (h : Frame a c k m P)
    (l : 2≤i) (u : i≤k+2) (g : i≤m → Fork.tail a k i P%2=0) :
    Answer a c P (3*a+i) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  let R:=duo a c P (3*a+i) (3*a+1)
  have q (j) (u : j<a) : R (3*a+j) ↔ j≠k+m ∧ j≠i ∧ j≠1 := by
    unfold R;rw [duo_eq,h.q _ u];unfold Gone D;omega
  have p:=(h.q i (by omega)).mpr (by omega)
  have t : cut a c P (3*a+i) (3*a+1) := ⟨(h.q _ (by omega)).mpr (by omega),by unfold D;omega⟩
  have f:=kept s.toSize h.f (x:=3*a+i) (y:=3*a+1) (by omega) (by omega)
  have q0 : R (3*a):=(q 0 (by omega)).mpr (by omega)
  have cap (x) (p : R x) (b : 4*a<x) : 4*a+k+2<x ∧ x<4*a+k+m := by
    have :=h.cap _ p.1.1 (by omega);have g:=p.1.2;have :=p.2;unfold D at this g;omega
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

theorem Frame.wide (s : Bounds a c k m) (h : Frame a c k m P)
    (l : 2≤i) (u : i<k+m) (e : i≤m → Fork.tail a k i P%2≠0) :
    Answer a c P (3*a+i) (3*a+m) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  have b : i≠m := by
    intro d;apply e (by omega)
    unfold Fork.tail;rw [pop0 (by intros;omega)]
  let R:=duo a c P (3*a+i) (3*a+m)
  have q (j) (u : j<a) : R (3*a+j) ↔ j≠k+m ∧ j≠i ∧ j≠m := by
    unfold R;rw [duo_eq,h.q _ u];unfold Gone D;omega
  have p:=(h.q i (by omega)).mpr (by omega)
  have t : cut a c P (3*a+i) (3*a+m) := ⟨(h.q _ (by omega)).mpr (by omega),by unfold D;omega⟩
  have cap (y) (p : R y) : y<4*a+min i m := by
    have :=h.cap _ p.1.1;have j:=p.1.2;have :=p.2;unfold D at this j;omega
  refine ⟨p,t,xMatch (P:=R) s (kept s.toSize h.f (by omega) (by omega))
    ((q 0 (by omega)).mpr (by omega)) ((q _ (by omega)).mpr (by omega))
    (iff_of_false (by intro p;have :=h.cap _ p.1.1 (by omega);omega)
      (by rw [Nat.add_assoc,q _ (by omega)];omega))
    (by intro y p;have :=cap y p;omega) ?_ ?_ ?_⟩
  · rw [Rim.popAdd _ (j:=4*a+min i m) (by omega) (by omega),
      pop0 (l:=4*a+min i m) (by intro y l u p;have :=cap _ p;omega),Nat.add_zero,
      popEq (Q:=P) (by intro y l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    by_cases v:i≤m
    · rw [Nat.min_eq_left v];exact (h.sep _ (by omega) v).resolve_right (e v)
    rw [Nat.min_eq_right (by omega)];exact h.evenX
  · change hs a R%2=0
    unfold R duo;rw [dual s t (by omega) (by omega),dual s p (by omega) (by omega)]
    have :=h.holes s;omega
  exact maxTwo (i:=i) (j:=i) (by intro t l u p;rw [CrestPass.hole,q _ (by omega)] at p;omega)

theorem Frame.low (s : Bounds a c k m) (h : Frame a c k m P)
    (l : x≤4*a) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  by_cases b : x≤3*a
  · exact allLow s h.f ((h.q 0 (by omega)).mpr (by omega))
      ((h.q _ (by omega)).mpr (by omega))
      ((h.q _ (by omega)).mpr (by omega)) x b
  rintro ⟨p,d⟩
  have z : x≠4*a:=by intro e;subst x;have :=h.cap _ p (by omega);omega
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  have w:=(h.q _ (by omega)).mp p
  by_cases g : k+2<i
  · exact (h.wide s (by omega) (by omega) (by omega)).reject ⟨p,d⟩
  by_cases v : i=1
  · subst i
    exact ((h.either s (i:=2) (by omega) (by omega) (fun _=>h.evenY)).flip
      (by unfold D;omega)).reject ⟨p,d⟩
  by_cases e : i≤m → Fork.tail a k i P%2=0
  · exact (h.either s (by omega) (by omega) e).reject ⟨p,d⟩
  exact (h.wide s (by omega) (by omega) (by omega)).reject ⟨p,d⟩

theorem Frame.loss (s : Bounds a c k m) (h : Frame a c k m P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind v ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,z⟩
    by_cases l : x≤4*a
    · exact h.low s l ⟨p,z⟩
    have r:=h.cap _ p (by omega)
    have total:=h.sum
    obtain ⟨y,l',u',p',j,g⟩:=neighbor p (by omega : 4*a+1≤x) (by omega : x<5*a) total
    have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
      (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    have a₀ (u) (l : 1≤u) (w : u≤k+2) (e : xs a u P%2=0) :
        xs a u (duo a c P x y)%2=0 :=
      keepLeft p p' j (by omega) l' (by omega) (by omega) (g _ (by omega) (by omega) e) e
    have b₀ (u) (l : 1≤u) (w : u≤m) (e : Fork.tail a k u P%2=0) :
        Fork.tail a k u (duo a c P x y)%2=0 := by
      unfold Fork.tail at e ⊢
      apply keepRight p p' j (by omega) u' (by omega) (by omega) _ e
      rw [Rim.popAdd _ (j:=4*a+k+u+1) (by omega) (by omega)] at total
      exact g _ (by omega) (by omega) (by omega)
    refine (Interval.recursion.mp z).2 ⟨_,⟨p',by unfold D;omega⟩,ih _ (t ▸ dec)
      ⟨kept s.toSize h.f (by omega) (by omega),?_,fun x p=>h.cap _ p.1.1,
       keepLeft p p' j (by omega) l' (by omega) (by omega) (by omega) total,a₀ _ (by omega) (by omega) h.evenX,b₀ _ (by omega) (by omega) h.evenY,
       fun i l u=>(h.sep _ l u).imp (a₀ _ l (by omega)) (b₀ _ l u)⟩ rfl⟩
    intro i u
    change duo a c P x y _ ↔ _
    rw [duo_eq,h.q _ u];apply and_iff_left;unfold Gone D;omega

#print axioms Frame.loss
end Slant

end
end Screen.DuoPass.Middle
