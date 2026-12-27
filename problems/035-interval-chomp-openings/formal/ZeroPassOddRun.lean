import ZeroPassOdd
namespace Screen.Coast.Narrow.AtEnd
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

def First (a j : Nat) (P : Board) : Prop :=
  1≤j ∧ j%2=1 ∧ P (3*a+j) ∧ ∀ t, 1≤t → t<j → ¬P (3*a+t)

theorem reach (p : First a j P) {b : Bool}
    (e : 1≤i) (d : i%2=1)
    (h : i+2<j → b=true) (g : i<j) :
    raised b (joint a k P (i+2)) (joint a k P (i+1))=true := by
  obtain ⟨l,u,z,v⟩:=p
  unfold raised
  simp only [joint,offB.mpr (v (i+1) (by omega) (by omega)),Bool.not_false,Bool.true_and]
  by_cases a₀ : i+2<j
  · rw [h a₀,Bool.or_true]
  rw [onB.mpr (show P (3*a+(i+2)) by rwa [show i+2=j by omega])]
  rfl

theorem run (m : Nat) {b : Bool} (p : First a j P)
    (f : ∀ i, 1≤i → i≤3+2*m → joint a k P i ∈ upBits)
    (g : (s,height a P (3+2*m)%2,b) ∈ qMark) (t : 3+2*m<j → b=true) :
    CrestRead.inside (joint a k P) Profile.right m s=1 := by
  induction m generalizing s b with
  | zero =>
    rw [CrestRead.inside]
    apply endOk (b:=b) _ (f 3 (by omega) (by omega)) (f 2 (by omega) (by omega))
      (f 1 (by omega) (by omega))
    · by_cases x : 1<j
      · rw [reach p (i:=1) (by omega) (by omega) t x,Bool.or_true]
      obtain ⟨l,u,z,v⟩:=p
      unfold joint;rw [onB.mpr (show P (3*a+1) by rwa [show 1=j by omega])];rfl
    have e : height a P 0=0 := pop0 (by intro y l u;omega)
    rw [show 3+2*0=0+1+1+1 by omega,rise,rise,rise,e,Nat.zero_add] at g
    exact g
  | succ m ih =>
    rw [CrestRead.inside]
    refine ih (fun i l u=>f i l (by omega)) ?_ (reach (k:=k) p (b:=b) (by omega) (by omega) t)
    rw [show 3+2*(m+1)=3+2*m+1+1 by omega,rise,rise] at g
    exact step g (f _ (by omega) (by omega)) (f _ (by omega) (by omega))

theorem top (m : Nat) (eq : 3+2*m+3=n)
    (p : First a j P) (u : j≤n)
    (f : ∀ i, 1≤i → i<n → joint a k P i ∈ upBits) (w : joint a k P n ∈ below)
    (g : (s,(1+height a P n)%2) ∈ leadN) :
    CrestRead.inside (joint a k P) Profile.right m (header m (joint a k P) s)=1 := by
  rw [←eq,rise,rise,rise] at g
  rw [←eq] at w
  refine run m p (fun i l u=>f i l (by omega)) ?_ (reach (k:=k) p (b:=false) (by omega) (by omega)
    (by have :=p.2.1;intro;omega))
  refine init ?_ w (f _ (by omega) (by omega)) (f _ (by omega) (by omega))
  simpa only [Nat.add_assoc,joint] using g

end
end Screen.Coast.Narrow.AtEnd
