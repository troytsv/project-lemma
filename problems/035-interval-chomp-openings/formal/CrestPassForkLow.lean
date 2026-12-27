import CrestPassForkSafe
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
  have q (j) (u : j<a) : R (3*a+j) ↔ j≠k+m ∧ j≠i ∧ j≠m := by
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
    have :=h.holes s;omega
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
  have w:=(h.q _ (by omega)).mp p
  by_cases g : k+2<i
  · exact (h.raise s g (by omega)).reject ⟨p,d⟩
  by_cases v : i=1
  · subst i
    exact ((h.either s (i:=2) (by omega) (by omega) (fun _=>h.small s (by omega) (by omega))).flip
      (by unfold D;omega)).reject ⟨p,d⟩
  by_cases e : i≤m → tail a k i P%2=0
  · exact (h.either s (by omega) (by omega) e).reject ⟨p,d⟩
  exact (h.wide s (by omega) (by omega) (by omega)).reject ⟨p,d⟩

#print axioms Safe.low
end Fork

end
end Screen.DuoPass.FifthHigh
