import EdgeFifthQOdd
namespace Screen.DuoPass.EdgeFifth
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem Last.easy (s : Bounds a c k m) (p : Last a c k m P)
    (lo : 2≤i) (hi : i<k+m-1) (d : i≠m-1)
    (even : P (4*a) → i<m-1 → i%2=0) :
    Loss a c off (Interval.duo a c P (3*a+i) (3*a+(m-1))) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  let R:=Interval.duo a c P (3*a+i) (3*a+(m-1))
  have f : Room a c (3*a) R := kept s.toSize p.f (by omega) (by omega)
  have q (j) (h : j<a) :
      R (3*a+j) ↔ j≠1 ∧ j≠k+m ∧ (j≠k+m-1 ∨ P (4*a)) ∧ j≠i ∧ j≠m-1 := by
    unfold R Interval.duo cut D
    rw [p.q j h]
    constructor
    · rintro ⟨⟨⟨j,k,d⟩,a⟩,b⟩;exact ⟨j,k,d,by omega⟩
    rintro ⟨x,y,z,u,v⟩;exact ⟨⟨⟨x,y,z⟩,by omega⟩,by omega⟩
  have z := (q 0 (by omega)).mpr ⟨by omega,by omega,.inl (by omega),by omega⟩
  have one : ¬R (3*a+1) := fun h=>((q _ (by omega)).mp h).1 rfl
  have hn : ¬R (3*a+k+m) := by
    rw [Nat.add_assoc];exact fun h=>((q _ (by omega)).mp h).2.1 rfl
  have qh : ¬R (3*a+(m-1)) := fun h=>h.2 (.inl rfl)
  have cap (j) (h : R j) := p.cap _ h.1.1
  change Loss a c off R
  by_cases b : P (4*a)
  · refine mismatch s.toSize s.e (by omega) f z one cap
      ⟨⟨b,by unfold D;omega⟩,by unfold D;omega⟩ hn qh ?_ ?_ ?_
    · rw [Nat.add_assoc];exact (q _ (by omega)).mpr ⟨by omega,by omega,.inr b,by omega⟩
    · apply CrestPass.countTwo (i:=i) (x:=m-1) lo (by omega) (by omega) (by omega) d
      intro y l u
      rw [CrestPass.hole,q _ (by omega)];simp only [b,or_true,true_and];omega
    intro y l u r
    have ne : i≠y := by intro h;have :=even b (by omega);omega
    exact (q y (by omega)).mpr ⟨by omega,by omega,.inr b,by omega⟩
  refine settled s.toSize s.e (by omega) f z one cap
    (iff_of_false (fun h=>b h.1.1) hn) ?_ ?_ (.inr qh)
  · rw [countThree (i:=m-1) (j:=k+m-1) (x:=i) (by omega) (by omega) (by omega)
      lo (by omega) d (by omega) ?_]
    · decide
    intro y l u
    rw [CrestPass.hole,q _ (by omega)];simp only [b,or_false];omega
  apply maxTwo (i:=i) (j:=i)
  intro y l u h
  rw [CrestPass.hole,q _ (by omega)] at h
  exact Or.inl (Classical.byContradiction fun g=>h ⟨by omega,by omega,.inl (by omega),g,by omega⟩)

theorem Last.zeroA (s : Bounds a c k m) (p : Last a c k m P) (b : P (4*a)) :
    Loss a c off (Interval.duo a c P (4*a) (3*a+(m+1))) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  let R:=Interval.duo a c P (4*a) (3*a+(m+1))
  have f : Room a c (3*a) R := kept s.toSize p.f (by omega) (by omega)
  have q (j) (h : j<a) : R (3*a+j) ↔ j≠1 ∧ j≠k+m ∧ j≠m+1 := by
    unfold R Interval.duo cut D
    rw [p.q j h];simp only [b,or_true,and_true];omega
  have hn : ¬R (3*a+k+m) := by
    rw [Nat.add_assoc];exact fun h=>((q _ (by omega)).mp h).2.1 rfl
  have g (z) (l : 2≤z) (u : z<k+m) : CrestPass.hole a R z ↔ z=m+1 := by
    rw [CrestPass.hole,q _ (by omega)];omega
  have v := (g (m+1) (by omega) (by omega)).mpr rfl
  refine settled s.toSize s.e (by omega) f ((q 0 (by omega)).mpr (by omega))
    (fun t=>((q 1 (by omega)).mp t).1 rfl) (fun _ t=>p.cap _ t.1.1)
    (iff_of_false (fun h=>h.1.2 (.inl rfl)) hn) ?_ ?_
    (.inl (witness (by omega) (by omega) v))
  · rw [popSingle (by omega) (by omega) v (fun j x y=>(g j x y).mp)];decide
  apply maxTwo (i:=m+1) (j:=m+1)
  intro y l u h;exact .inl ((g y (by omega) (by omega)).mp h)
#print axioms Last.easy
#print axioms Last.zeroA
end
end Screen.DuoPass.EdgeFifth
