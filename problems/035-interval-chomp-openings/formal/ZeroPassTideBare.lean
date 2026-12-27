import CoastPassBare
namespace Screen.DuoPass.FifthHigh.Tide
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
open Screen.Coast.Narrow

def wave : List (Nat × Nat) := [(176,0),(178,1)]

theorem wake {u v w : Joint}
    (h : (s,b) ∈ rim) (hu : u ∈ glyphs) (hv : v ∈ glyphs) (hw : w ∈ glyphs)
    (t : u.h=false ∧ v.h=true ∧ w.h=false) :
    (openAt u v w s,(b + space u.q + gap v + gap w)%2) ∈ wave := by
  have d : (rim.all fun p => glyphs.all fun u => glyphs.all fun v =>
    glyphs.all fun w => decide ((u.h=false ∧ v.h=true ∧ w.h=false) → (openAt u v w p.1,(p.2+space u.q+gap v+gap w)%2) ∈ wave)) = true :=
      by decide +kernel
  have g := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp d _ h) _ hu) _ hv) _ hw
  exact (of_decide_eq_true g) t

theorem nextWave {u v : Joint}
    (p : (s,(x+gap v+gap u)%2) ∈ wave) (hu : u ∈ glyphs) (hv : v ∈ glyphs) :
    (stride u v s,x%2) ∈ wave := by
  have d : ((wave).all fun p => glyphs.all fun u => glyphs.all fun v =>
    decide ((stride u v p.1,(p.2+gap u+gap v)%2) ∈ wave)) = true :=
      by decide +kernel
  have g := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp d _ p) _ hu) _ hv
  rw [show ((x+gap v+gap u)%2+gap u+gap v)%2=x%2 by omega] at g
  exact of_decide_eq_true g

theorem closeWave {u v w : Joint} {z : Bool}
    (p : (s,(1+space z+gap w+gap v+gap u)%2) ∈ wave)
    (hu : u ∈ glyphs) (hv : v ∈ glyphs) (hw : w ∈ glyphs) :
    doneAt u v w ⟨true,true,z⟩ s = 1 := by
  have d : ((wave).all fun p => glyphs.all fun u => glyphs.all fun v =>
    glyphs.all fun w =>
      if (1+space z+gap w+gap v+gap u)%2=p.2 then
        doneAt u v w ⟨true,true,z⟩ p.1 == 1 else true) = true := by
    cases z <;> decide +kernel
  have g := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp d _ p) _ hu) _ hv) _ hw
  rw [ite_eq_left rfl,beq_iff_eq] at g
  exact g

theorem readWave {z : Bool} (m : Nat)
    (f : ∀ j, 1≤j → j≤3+2*m → joint a k P j ∈ glyphs)
    (h : (s,(1+space z+(CrestPass.remains a k P (3+2*m)+space (joint a k P 1).q))%2) ∈ wave) :
    CrestRead.inside (joint a k P) ⟨true,true,z⟩ m s = 1 := by
  induction m generalizing s with
  | zero =>
    rw [CrestRead.inside]
    apply closeWave _ (f 3 (by omega) (by omega)) (f 2 (by omega) (by omega))
      (f 1 (by omega) (by omega))
    have e : CrestPass.remains a k P 1 + space (joint a k P 1).q = gap (joint a k P 1) := by
      unfold CrestPass.remains
      rw [grow _ (by omega : k+1≤k+1),pop0 (by intro j u v;omega),
        pop0 (by intro j u v;omega)]
      simp only [gap,joint,Nat.add_assoc,spaceInk,Nat.zero_add]
      omega
    rw [show 3+2*0=1+1+1 by omega,follows _ _ _ (by omega),follows _ _ _ (by omega)] at h
    rw [←e]
    simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h
  | succ m ih =>
    rw [CrestRead.inside]
    apply ih (fun j l u=>f _ l (by omega))
    apply nextWave _ (f _ (by omega) (by omega)) (f _ (by omega) (by omega))
    rw [show 3+2*(m+1)=3+2*m+1+1 by omega,follows _ _ _ (by omega),
      follows _ _ _ (by omega)] at h
    rw [show 3+2*m+2=3+2*m+1+1 by omega]
    simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h


theorem exposed (sz : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (cap : ∀ y, P y → y≤4*a)
    (h₀ : ¬P (3*a+(k+n))) (h₁ : P (3*a+(k+(n-1)))) (h₂ : ¬P (3*a+(k+(n-2))))
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (few : pop (CrestPass.hole a P) (n+1) (k+1) ≤ 2) :
    Loss a c off P := by
  have :=sz.sum; have :=sz.offset; have :=sz.l; have :=sz.w
  refine readBoard sz.toSize sz.e (by omega) f q0 cap few ?_
  intro m s e b g
  have top : (joint a k P n).h=false := by
    unfold joint;rw [Nat.add_assoc];exact offB.mpr h₀
  have t1 : (joint a k P (3+2*m+2)).h=true := by
    rw [show 3+2*m+2=n-1 by omega];unfold joint;rw [Nat.add_assoc];exact onB.mpr h₁
  have t2 : (joint a k P (3+2*m+1)).h=false := by
    rw [show 3+2*m+1=n-2 by omega];unfold joint;rw [Nat.add_assoc];exact offB.mpr h₂
  have eq : pop (CrestPass.hole a P) 1 (a+1) =
      space (joint a k P 1).q + pop (CrestPass.hole a P) 2 (k+n) +
      space (joint a k P n).h + space (ink P (4*a)) := by
    rw [grow _ (by omega)]
    have g₀ : a=k+n+1 := by omega
    rw [g₀]
    rw [grow _ (by omega),Rim.popAdd _ (j:=2) (by omega) (by omega),grow _ (by omega),
      pop0 (by intro j u v;omega),Nat.zero_add]
    simp only [joint,Nat.add_assoc,spaceInk]
    rw [show 4*(k+(n+1))=3*(k+(n+1))+(k+(n+1)) by omega,spaceInk]
  rw [eq,←e] at d
  rw [splitCount _ _ _ _ (by omega)] at d
  rw [←e] at b top
  rw [header]
  apply readWave m (fun j l u=>g j l (by omega))
  have e' := wake b (g _ (by omega : 1≤3+2*m+3) (by omega))
    (g _ (by omega : 1≤3+2*m+2) (by omega)) (g _ (by omega : 1≤3+2*m+1) (by omega)) ⟨top,t1,t2⟩
  generalize (joint a k P (3+2*m+3))=u at top e' d ⊢
  generalize (joint a k P (3+2*m+2))=v at e' d ⊢
  generalize (joint a k P (3+2*m+1))=w at e' d ⊢
  have val : space u.h=1 := by rw [top];rfl
  rw [show (1 + space (ink P (4*a)) +
    (CrestPass.remains a k P (3+2*m) + space (joint a k P 1).q))%2 =
    (pop (CrestPass.hole a P) (3+2*m+3+1) (k+1)+space u.q+gap v+gap w)%2 by omega]
  exact e'


#print axioms exposed
end
end Screen.DuoPass.FifthHigh.Tide
