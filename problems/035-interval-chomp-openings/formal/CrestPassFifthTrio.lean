import CrestPassSettle
namespace Current.Wide.Arch.CrestPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

namespace Trio
def states : List (Nat × Nat) := [(177,1),(195,1),(197,1),(200,1),(215,1),(216,2)]

theorem init {u v w : Joint}
    (h : (s,b) ∈ rim) (hu : u ∈ glyphs) (hv : v ∈ glyphs) (hw : w ∈ glyphs)
    (d : b+gap u+gap v+gap w+x=3) (eb : 1≤b) (ex : 1≤x) :
    (openAt u v w s,x) ∈ states := by
  have t : rim.all (fun p=>glyphs.all fun u=>glyphs.all fun v=>glyphs.all fun w=>
      let n:=p.2+gap u+gap v+gap w
      if 1≤p.2 ∧ n≤2 then decide ((openAt u v w p.1,3-n) ∈ states) else true) = true := by
    decide +kernel
  have z:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp t _ h) _ hu) _ hv) _ hw
  simp only [ite_eq_left (And.intro eb (show b+gap u+gap v+gap w≤2 by omega)),decide_eq_true_eq] at z
  rwa [show 3-(b+gap u+gap v+gap w)=x by omega] at z

theorem step {u v : Joint} (h : (s,b) ∈ states) (hu : u ∈ glyphs) (hv : v ∈ glyphs)
    (d : x+gap u+gap v=b) (l : 1≤x) :
    (stride u v s,x) ∈ states := by
  have t : states.all (fun p=>glyphs.all fun u=>glyphs.all fun v=>
      if gap u+gap v<p.2 then decide ((stride u v p.1,p.2-(gap u+gap v)) ∈ states)
      else true) = true := by decide +kernel
  have z:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp t _ h) _ hu) _ hv
  simp only [ite_eq_left (show gap u+gap v<b by omega),decide_eq_true_eq] at z
  rwa [show b-(gap u+gap v)=x by omega] at z

theorem endCase {u v w : Joint} (h : (s,b) ∈ states)
    (hu : u ∈ glyphs) (hv : v ∈ glyphs) (hw : w ∈ glyphs)
    (d : gap u+gap v+gap w=b) (f : v.q=false ∨ (u.q=false ∧ w.q=true)) :
    doneAt u v w ⟨true,true,false⟩ s = 1 := by
  have t : states.all (fun p=>glyphs.all fun u=>glyphs.all fun v=>glyphs.all fun w=>
      if gap u+gap v+gap w=p.2 ∧ (v.q=false ∨ (u.q=false ∧ w.q=true)) then
        doneAt u v w ⟨true,true,false⟩ p.1 == 1 else true) = true := by decide +kernel
  have z:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp t _ h) _ hu) _ hv) _ hw
  simpa only [ite_eq_left (And.intro d f),beq_iff_eq] using z

def left (a k : Nat) (P : Pos) (i : Nat) := remains a k P i + space (joint a k P 1).q

theorem next (a k : Nat) (P : Pos) (l : 1≤i) :
    left a k P (i+1) = left a k P i + gap (joint a k P (i+1)) := by
  unfold left; rw [follows _ _ _ l]; omega

theorem base (a k : Nat) (P : Pos) :
    left a k P 3 = gap (joint a k P 3)+gap (joint a k P 2)+gap (joint a k P 1) := by
  rw [next _ _ _ (by omega : 1≤2),next _ _ _ (by omega : 1≤1)]
  unfold left remains
  rw [grow _ (by omega : k+1≤k+1),pop0 (by intro j u v;omega),
    pop0 (by intro j u v;omega)]
  simp only [gap,joint,Nat.add_assoc,spaceInk,Nat.zero_add,show 1+1=2 by decide,show 2+1=3 by decide]; omega

theorem plenty (a k : Nat) (P : Pos) (l : 3≤i)
    (e : ¬P (3*a+2) ∨ ¬P (3*a+3)) : 1≤left a k P i := by
  induction l with
  | refl =>
    rw [base]
    unfold gap
    rcases e with h|h
    · rw [show space (joint a k P 2).q=1 by simp only [joint,offB.mpr h];rfl];omega
    · rw [show space (joint a k P 3).q=1 by simp only [joint,offB.mpr h];rfl];omega
  | @step j u ih => change 3≤j at u;rw [next _ _ _ (by omega : 1≤j)];omega

theorem trace (m : Nat)
    (g : ∀ j, 1≤j → j≤3+2*m → joint a k P j ∈ glyphs)
    (e : ¬P (3*a+2) ∨ ¬P (3*a+3) ∧ P (3*a+1))
    (h : (s,left a k P (3+2*m)) ∈ states) :
    inside (joint a k P) right m s = 1 := by
  induction m generalizing s with
  | zero =>
    rw [inside]
    apply endCase h (g 3 (by omega) (by omega)) (g 2 (by omega) (by omega))
      (g 1 (by omega) (by omega))
    · exact (base _ _ _).symm
    simpa only [joint,offB,onB] using e
  | succ m ih =>
    rw [inside]
    apply ih (fun j l u=>g _ l (by omega))
    apply step h (g _ (by omega) (by omega)) (g _ (by omega) (by omega))
    · rw [show 3+2*(m+1)=3+2*m+1+1 by omega,next _ _ _ (by omega),
        next _ _ _ (by omega),show 3+2*m+1+1=3+2*m+2 by omega]
      omega
    apply plenty _ _ _ (by omega)
    exact e.imp_right And.left

#print axioms trace
end Trio
end
end Current.Wide.Arch.CrestPass
