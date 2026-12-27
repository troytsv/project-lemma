import CrestPassForkMoreSafe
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


theorem Safe.small (s : Bounds a c k m) (h : Safe a c k m P) (l : 1≤i) (u : i≤3) :
    tail a k i P%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  unfold tail
  rw [Rim.popAdd _ (j:=4*a+k+3+1) (by omega) (by omega),pop0
    (by intro y b e p;have :=h.cap _ p (by omega);omega),Nat.zero_add]
  exact h.evenY

theorem Safe.wide (s : Bounds a c k m) (h : Safe a c k m P)
    (l : 2≤i) (u : i≤m) (e : tail a k i P%2≠0) :
    Answer a c P (3*a+i) (3*a+m) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  have b : i<m := by
    apply Nat.lt_of_not_ge;intro d;apply e
    unfold tail;rw [pop0 (by intros;omega)]
  let R:=duo a c P (3*a+i) (3*a+m)
  have q (j) (u : j≤k+3 ∨ j=k+m) : R (3*a+j) ↔ j≠k+m ∧ j≠i ∧ j≠m := by
    unfold R;rw [duo_eq,h.q _ u];unfold Gone D;omega
  have p:=(h.q i (by omega)).mpr (by omega)
  have t : cut a c P (3*a+i) (3*a+m) := ⟨(h.q _ (by omega)).mpr (by omega),by unfold D;omega⟩
  have cap (y) (p : R y) : y<4*a+i := by
    have :=h.cap _ p.1.1;have j:=p.1.2;have :=p.2;unfold D at this j;omega
  refine ⟨p,t,xMatch (P:=R) s (kept s.toSize h.f (by omega) (by omega))
    ((q 0 (by omega)).mpr (by omega)) ((q _ (by omega)).mpr (by omega))
    (iff_of_false (by intro p;have :=h.cap _ p.1.1 (by omega);omega)
      (by rw [Nat.add_assoc,q _ (by omega)];omega))
    (by intro y p;have :=cap y p;omega) ?_ ?_ ?_⟩
  · rw [Rim.popAdd _ (j:=4*a+i) (by omega) (by omega),
      pop0 (l:=4*a+i) (by intro y l u p;have :=cap _ p;omega),Nat.add_zero,
      popEq (Q:=P) (by intro y l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    exact (h.sep _ (by omega) u).resolve_right e
  · change hs a R%2=0
    unfold R duo;rw [dual s t (by omega) (by omega),dual s p (by omega) (by omega)]
    have :=h.d;omega
  rw [pop0 (by intro t l u p;exact p ((q _ (by omega)).mpr (by omega)))];omega

theorem Safe.low (s : Bounds a c k m) (h : Safe a c k m P)
    (l : x≤4*a) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  by_cases b : x≤3*a
  · exact allLow s h.f ((h.q 0 (by omega)).mpr (by omega))
      ((h.q _ (by omega)).mpr (by omega))
      ((h.q _ (by omega)).mpr (by omega)) x b
  rintro ⟨p,d⟩
  have z : x≠4*a:=by intro e;subst x;have :=h.cap _ p (by omega);omega
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  have w : i≠k+m:=by intro e;subst i;exact (h.q _ (by omega)).mp p rfl
  by_cases g : k+2<i
  · exact (h.raise s g (by omega) p).reject ⟨p,d⟩
  by_cases v : i=1
  · subst i
    exact ((h.either s (i:=2) (by omega) (by omega) (fun _=>h.small s (by omega) (by omega))).flip
      (by unfold D;omega)).reject ⟨p,d⟩
  by_cases e : i≤m → tail a k i P%2=0
  · exact (h.either s (by omega) (by omega) e).reject ⟨p,d⟩
  exact (h.wide s (by omega) (by omega) (by omega)).reject ⟨p,d⟩

#print axioms Safe.low

theorem Safe.sum (s : Bounds a c k m) (h : Safe a c k m P) : pop P (4*a+1) (5*a)%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  have v:=h.evenX;unfold xs at v
  have w:=h.evenY;unfold tail at w
  rw [Rim.popAdd _ (j:=4*a+(k+2)) (by omega) (by omega),
    Rim.popAdd _ (l:=4*a+(k+2)) (j:=4*a+k+3+1) (by omega) (by omega),
    pop0 (l:=4*a+(k+2)) (by intro j l u p;have :=h.cap _ p (by omega);omega)]
  omega

theorem Safe.loss (s : Bounds a c k m) (h : Safe a c k m P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind v ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,z⟩
    by_cases l : x≤4*a
    · exact h.low s l ⟨p,z⟩
    have r:=h.cap _ p (by omega)
    have total:=h.sum s
    obtain ⟨y,l',u',p',j,g⟩:=neighbor p (by omega : 4*a+1≤x) (by omega : x<5*a) total
    have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
      (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    have a₀ (u) (l : 1≤u) (w : u≤k+2) (e : xs a u P%2=0) :
        xs a u (duo a c P x y)%2=0 :=
      keepLeft p p' j (by omega) l' (by omega) (by omega) (g _ (by omega) (by omega) e) e
    have b₀ (u) (l : 1≤u) (w : u≤m) (e : tail a k u P%2=0) :
        tail a k u (duo a c P x y)%2=0 := by
      unfold tail at e ⊢
      apply keepRight p p' j (by omega) u' (by omega) (by omega) _ e
      rw [Rim.popAdd _ (j:=4*a+k+u+1) (by omega) (by omega)] at total
      exact g _ (by omega) (by omega) (by omega)
    refine (Interval.recursion.mp z).2 ⟨_,⟨p',by unfold D;omega⟩,ih _ (t ▸ dec)
      ⟨kept s.toSize h.f (by omega) (by omega),?_,?_,fun x p=>h.cap _ p.1.1,
       a₀ _ (by omega) (by omega) h.evenX,b₀ _ (by omega) (by omega) h.evenY,
       fun i l u=>(h.sep _ l u).imp (a₀ _ l (by omega)) (b₀ _ l u)⟩ rfl⟩
    · intro i u
      change duo a c P x y _ ↔ _
      rw [duo_eq,h.q _ u];apply and_iff_left;unfold Gone D;omega
    change hs a (cut a c (cut a c P x) y)%2=0
    rw [extra (by omega),extra (by omega)];exact h.d

#print axioms Safe.loss
end Fork.More

end
end Screen.DuoPass.FifthHigh
