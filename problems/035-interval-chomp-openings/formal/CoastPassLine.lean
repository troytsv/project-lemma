import CoastPassLower
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000


namespace Shore
variable {l m u : Nat}


structure Line (a c n : Nat) (P : Board) : Prop extends Lower a c P where
  pair : ∀ j,2≤j → j<n → j%2=0 → (P (4*a+j) ↔ P (4*a+j+1))
  e : pop P (4*a+2) (5*a+1)%2=0

theorem Line.even (h : Line a c n P) (l : 2≤j) (u : j≤n) (e : j%2=0) :
    pop P (4*a+2) (4*a+j)%2=0 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases d : j=2
    · subst j
      rw [pop0 (by intros;omega)]
    have w:=ih (j-2) (by omega) (by omega) (by omega) (by omega)
    have r:=h.pair (j-2) (by omega) (by omega) (by omega)
    rw [show 4*a+j=4*a+(j-2)+1+1 by omega,grow _ (by omega),grow _ (by omega)]
    unfold bit;rw [r];split <;> omega

theorem Line.below (s : Bounds a c k n) (h : Line a c n P) (x) (u : x≤4*a) :
    ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  by_cases v : x≤3*a+1
  · exact h.low s x v
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  by_cases t : n<j
  · exact ((h.pass s (by omega) (by omega) t (by omega) (.inr rfl)
      (h.even (by omega) (Nat.le_refl _) s.e)).flip (by unfold D;omega))
      |>.reject
  by_cases w : pop P (4*a+2) (4*a+j)%2=0
  · exact (h.pass s (by omega) (by omega) (by omega : n<n+1) (by omega) (.inl rfl) w).reject
  have jo : j%2=1 := by
    by_cases d : j%2=0
    · exact False.elim (w (h.even (by omega) (by omega) d))
    omega
  obtain ⟨z,b,t,p,m⟩:=popMin (show pop P (4*a+2) (4*a+j)≠0 by omega)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤z)
  have e : i%2=0 := by
    by_cases q : i%2=0
    · exact q
    apply False.elim
    exact m (4*a+(i-1)) (by omega) (by omega)
      ((h.pair _ (by omega) (by omega) (by omega)).mpr (by rw [show 4*a+(i-1)+1=4*a+i by omega];exact p))
  refine Port.use s ⟨h.toLower,by omega,by omega,jo,⟨i,by omega,by omega,e,p,?_⟩,by omega⟩
  intro y q g
  have :=h.cap _ q
  exact Nat.le_of_not_gt (fun d=>m _ (by omega) d q)

theorem Line.companion (s : Bounds a c k n) (h : Line a c n P)
    (p : P x) (l : 4*a<x) :
    ∃ y, 4*a<y ∧ P y ∧ x≠y ∧ (∀ j,2≤j → j<n → j%2=0 →
      ((4*a+j=x ∨ 4*a+j=y) ↔ (4*a+j+1=x ∨ 4*a+j+1=y))) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.cap _ p
  by_cases t : 4*a+n≤x
  · have d:=h.e
    rw [Gap.add _ (by omega : 4*a+2≤4*a+n) (by omega)] at d
    have :=h.even (by omega) (Nat.le_refl _) s.e
    obtain ⟨y,v,w,q,ne⟩:=popOther t (by omega : x<5*a+1) p (by omega)
    exact ⟨y,by omega,q,by omega,by intros;omega⟩
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤x)
  by_cases w : i%2=0
  · exact ⟨_,by omega,(h.pair i (by omega) (by omega) w).mp p,by omega,by intros;omega⟩
  refine ⟨4*a+(i-1),by omega,(h.pair _ (by omega) (by omega) (by omega)).mpr ?_,by omega,by intros;omega⟩
  rw [show 4*a+(i-1)+1=4*a+i by omega];exact p

#print axioms Line.below
#print axioms Line.companion

end Shore
end
end Screen.Coast.Narrow
