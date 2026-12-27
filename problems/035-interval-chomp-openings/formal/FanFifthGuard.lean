import FanFifthCover
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Coast Coast.GapPass CoastPass
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false
variable {n t : Nat}
section
variable (s : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (a0 : P (4*a)) (h : ∀ i, 1≤i → i≤n → (P (3*a+k+i) ↔ i≠n))
include s f q0 a0 h


theorem off0 (l : 3≤t) (u : t<n) (o : t%2=1) :
    Answer a c P (2*a+(t)) (2*a+0) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine reduceOff s f q0 a0 h (by omega) (by omega) (by omega) (by omega) ?_
  intro m b g e
  simp only [show t≤n by omega, show ¬k+t≤n by omega,decide_true,decide_false, and_true,and_false]
  refine line (b:=pair) l (by omega) ?_ ?_ ?_ ?_ ?_ (by intro;exact ⟨rfl,rfl⟩) (by omega)
  all_goals
    intros
    rw [e _ (by omega) (by omega)]
    simp only [behindH,pair,lastN,dropD,Joint.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not,true_and]
    omega

theorem off1 (l : 3≤t) (u : t<n) (o : t%2=0) :
    Answer a c P (2*a+(t)) (2*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine reduceOff s f q0 a0 h (by omega) (by omega) (by omega) (by omega) ?_
  intro m b g e
  simp only [show t≤n by omega, show ¬k+t≤n by omega,decide_true,decide_false, and_true,and_false]
  refine line (b:=dropD) l (by omega) ?_ ?_ ?_ ?_ ?_ (by omega) (by intro;exact ⟨rfl,rfl⟩)
  all_goals
    intros
    rw [e _ (by omega) (by omega)]
    simp only [behindH,pair,lastN,dropD,Joint.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not,true_and]
    omega

theorem off2 (l : 3≤t) (u : t<n) (o : t%2=1) :
    Answer a c P (2*a+(k+t)) (2*a+0) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine reduceOff s f q0 a0 h (by omega) (by omega) (by omega) (by omega) ?_
  intro m b g e
  simp only [show t≤n by omega, show ¬k+t≤n by omega,decide_true,decide_false, and_true,and_false]
  apply cutWord choice2 l (by omega) o
  all_goals
    intros
    rw [e _ (by omega) (by omega)]
    simp only [behindH,pair,lastN,dropD,Joint.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not,true_and]
    omega

theorem off3 (l : 3≤t) (u : t<n) (o : t%2=0) :
    Answer a c P (2*a+(k+t)) (2*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine reduceOff s f q0 a0 h (by omega) (by omega) (by omega) (by omega) ?_
  intro m b g e
  simp only [show t≤n by omega, show ¬k+t≤n by omega,decide_true,decide_false, and_true,and_false]
  apply cutWord choice3 l (by omega) o
  all_goals
    intros
    rw [e _ (by omega) (by omega)]
    simp only [behindH,pair,lastN,dropD,Joint.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not,true_and]
    omega
end
theorem guardOff (s : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : P (3*a+1)) (a0 : P (4*a)) (h : ∀ i, 1≤i → i≤n → (P (3*a+k+i) ↔ i≠n))
    (v : ¬goodAt a c off P (2*a+(k+n))) (x : Nat) (l : x≤3*a) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have g : Room a c (3*a+1) P := by
    refine ⟨f.toReady,?_⟩
    intro y b d
    by_cases w : y<3*a
    · exact f.haveAt y b w
    rwa [show y=3*a by omega]
  by_cases w : x=3*a
  · subst x;exact (zero s.toSize s.e g (by omega)).reject
  by_cases w₀ : x<2*a
  · exact fun y=>g.clear s.toSize (by omega) ⟨x,w₀,y⟩
  have di (j) (u : 1≤j) (t : j≤2) :=
    pairD s.toSize s.e f u (by omega) (by
      intro y b
      have : y=0 ∨ y=1 := by omega
      rcases this with rfl|rfl <;> assumption)
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a≤x)
  by_cases a₀ : j=0
  · subst j;exact (basePair s.toSize s.e f).reject
  by_cases b : j=n
  · subst j;exact ((basePair s.toSize s.e f).flip (by unfold D;omega)).reject
  by_cases d : j≤2
  · exact (di j (by omega) d).reject
  by_cases y : j<n
  · by_cases w : j%2=1
    · exact (off0 s f q0 a0 h (by omega) y w).reject
    exact (off1 s f q0 a0 h (by omega) y (by omega)).reject
  by_cases g : j≤k
  · exact (plain s.toSize s.e f (by omega) g).reject
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : k≤j)
  by_cases p : r≤2
  · rw [←Nat.add_assoc]
    exact ((di r (by omega) p).flip (by unfold D;omega)).reject
  by_cases y : r=n
  · subst r; exact v
  by_cases t : r%2=1
  · exact (off2 s f q0 a0 h (by omega) (by omega) t).reject
  exact (off3 s f q0 a0 h (by omega) (by omega) (by omega : r%2=0)).reject


#print axioms guardOff
end
end Screen.DuoPass.FanFifth
