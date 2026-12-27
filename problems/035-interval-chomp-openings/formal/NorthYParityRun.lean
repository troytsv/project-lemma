import NorthYParityTest
namespace Screen.RowTwo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Board}
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000

theorem closeRun {z : Bool} (m : Nat) (h : (s,b) ∈ states)
    (u : ∀ j, 1≤j → j≤3+2*m → joint a k P j ∈ glyphs)
    (p : P (3*a+1)) (r : ¬P (3*a+2))
    (h₁ : z=true ↔ (b+CrestPass.remains a k P (3+2*m))%2=0) :
    CrestRead.inside (joint a k P) ⟨true,true,z⟩ m s=1 := by
  induction m generalizing s b with
  | zero =>
    have e : CrestPass.remains a k P 1 = gap (joint a k P 1) := by
      unfold CrestPass.remains
      rw [grow _ (by omega : k+1≤k+1),pop0 (by intro j u v;omega),pop0 (by intro j u v;omega)]
      simp only [gap,joint,onB.mpr p,spaceInk,Nat.add_assoc]
      rw [show space true=0 by rfl];omega
    rw [show 3+2*0=1+1+1 by omega,follows _ _ _ (by omega),follows _ _ _ (by omega),e,show 1+1+1=3 by rfl,show 1+1=2 by rfl] at h₁
    have t:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      finishOK _ h) _ (u 3 (by omega) (by omega))) _ (u 2 (by omega) (by omega))) _ (u 1 (by omega) (by omega))
    have d:z=decide ((b+gap (joint a k P 3)+gap (joint a k P 2)+gap (joint a k P 1))%2=0):=by
      apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,h₁];omega
    have v:(joint a k P 2).q=false ∧ (joint a k P 1).q=true:=⟨offB.mpr r,onB.mpr p⟩
    rw [CrestRead.inside,d]
    simpa only [ite_eq_left v,beq_iff_eq] using t
  | succ m ih =>
    have t:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      nextOK _ h) _ (u (3+2*m+2) (by omega) (by omega))) _ (u (3+2*m+1) (by omega) (by omega))
    rw [CrestRead.inside]
    apply ih (of_decide_eq_true t) (fun j l v=>u j l (by omega))
    rw [show 3+2*(m+1)=3+2*m+1+1 by omega,follows _ _ _ (by omega),follows _ _ _ (by omega),
      show 3+2*m+1+1=3+2*m+2 by omega] at h₁
    rw [h₁];omega

theorem countHoles (P : Board) {l t : Nat} (u : l≤t) :
    pop (CrestPass.hole a P) l t + pop P (3*a+l) (3*a+t)=t-l := by
  induction t with
  | zero =>rw [pop0 (by omega : ∀ j,l≤j → j<0 → ¬CrestPass.hole a P j),pop0 (by intro j b h;omega)];omega
  | succ t ih =>
    by_cases d:l≤t
    · rw [grow _ d,←Nat.add_assoc,grow _ (by omega)]
      have :=ih d
      by_cases w:P (3*a+t)
      · rw [bit1 w,bit0 (show ¬CrestPass.hole a P t from fun h=>h w)];omega
      rw [bit0 w,bit1 (show CrestPass.hole a P t from w)];omega
    rw [pop0 (by intro j h k;omega),pop0 (by intro j h k;omega)];omega
#print axioms closeRun
end
end Screen.RowTwo
