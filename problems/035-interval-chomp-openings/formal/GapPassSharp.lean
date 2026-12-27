import GapPassPair
import CoastPassParity
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass


def tailStates : List (Nat × Nat) := [(178,1),(179,0),(689,1),(176,0),(731,1),(691,0)]

def bars : List Joint := [solid,behindH]
theorem tailSteps : (tailStates.all fun p=>bars.all fun u=>bars.all fun v=>
    decide ((stride u v p.1,(p.2+space u.q+space v.q)%2) ∈ tailStates))=true := by decide +kernel
theorem tailDone : (tailStates.all fun p=>bars.all fun u=>bars.all fun v=>
    if p.2=(space u.q+space v.q)%2 then doneAt u v behindH ⟨true,true,true⟩ p.1 == 1
    else true)=true := by decide +kernel

def edge (a : Nat) (P : Board) (i : Nat) :=
  ∃ r, 2≤r ∧ r<i ∧ r%2=0 ∧ ¬P (3*a+r) ∧ ∀ j, r<j → j≤i → P (3*a+j)
def blanks (a : Nat) (P : Board) (i : Nat) := pop (hole a P) 2 (i+1)
theorem moreBlanks (l : 1≤j) :
    blanks a P (j+1)=blanks a P j + space (joint a k P (j+1)).q := by
  unfold blanks;rw [grow _ (by omega)];simp only [joint,spaceInk]
theorem stamp (f : joint a k P j ∈ bars) (q : P (3*a+j)) : joint a k P j=solid := by
  have g : (joint a k P j).q=true:=onB.mpr q
  simp only [bars,List.mem_cons,List.not_mem_nil,or_false] at f
  rcases f with h|h
  · exact h
  rw [h] at g;contradiction
theorem stampOff (f : joint a k P j ∈ bars) (q : ¬P (3*a+j)) : joint a k P j=behindH := by
  have g : (joint a k P j).q=false:=offB.mpr q
  simp only [bars,List.mem_cons,List.not_mem_nil,or_false] at f
  rcases f with h|h
  · rw [h] at g;contradiction
  exact h

theorem runEdge (m : Nat)
    (f : ∀ j, 1≤j → j≤3+2*m → joint a k P j ∈ bars)
    (q : ¬P (3*a+1))
    (h : (t,blanks a P (3+2*m)%2) ∈ tailStates ∨
      (t=177 ∧ blanks a P (3+2*m)%2=1 ∧ edge a P (3+2*m))) :
    inside (joint a k P) ⟨true,true,true⟩ m t=1 := by
  induction m generalizing t with
  | zero =>
    rw [inside,stampOff (f _ (by omega) (by omega)) q]
    rcases h with h|⟨rfl,_,r,g,u,_,d,p⟩
    · have h₁:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp tailDone _ h)
        _ (f 3 (by omega) (by omega))) _ (f 2 (by omega) (by omega))
      have z : blanks a P 1=0 := pop0 (by intros;omega)
      have b : blanks a P (3+2*0)%2=(space (joint a k P 3).q+space (joint a k P 2).q)%2 := by
        rw [show 3+2*0=1+1+1 by omega,moreBlanks (k:=k) (by omega),moreBlanks (k:=k) (by omega),z]
        simp only [Nat.reduceAdd];omega
      rw [ite_eq_left b,beq_iff_eq] at h₁; exact h₁
    rw [stamp (f 3 (by omega) (by omega)) (p 3 (by omega) (by omega)),
      stampOff (f 2 (by omega) (by omega)) (by rwa [show 2=r by omega])]
    decide +kernel
  | succ m ih =>
    rw [inside]
    apply ih (fun j l u=>f _ l (by omega))
    let j:=3+2*m
    have z : blanks a P (3+2*(m+1))=blanks a P j +
        space (joint a k P (j+1)).q + space (joint a k P (j+2)).q := by
      rw [show 3+2*(m+1)=j+1+1 by omega,moreBlanks (k:=k) (by omega),moreBlanks (k:=k) (by omega)]
    rcases h with h|⟨rfl,d,r,g,u,o,w,p⟩
    · have h₁:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp tailSteps _ h)
        _ (f (j+2) (by omega) (by omega))) _ (f (j+1) (by omega) (by omega))
      rw [show (blanks a P (3+2*(m+1))%2 + space (joint a k P (j+2)).q +
          space (joint a k P (j+1)).q)%2=blanks a P j%2 by omega] at h₁
      exact .inl (of_decide_eq_true h₁)
    have a₀:=stamp (f (j+2) (by omega) (by omega)) (p _ (by omega) (by omega))
    by_cases eq : r=j+1
    · have b₀:=stampOff (f (j+1) (by omega) (by omega)) (by rwa [←eq])
      rw [a₀,b₀] at z
      change _=blanks a P j+0+1 at z
      left
      change (stride (joint a k P (j+2)) (joint a k P (j+1)) 177,blanks a P j%2) ∈ tailStates
      rw [a₀,b₀,show blanks a P j%2=0 by omega]
      decide +kernel
    have b₀:=stamp (f (j+1) (by omega) (by omega)) (p _ (by omega) (by omega))
    rw [a₀,b₀] at z
    change _=blanks a P j+0+0 at z
    refine .inr ⟨?_,by change blanks a P j%2=1; omega,r,g,by omega,o,w,fun _ l v=>p _ l (by omega)⟩
    change stride (joint a k P (j+2)) (joint a k P (j+1)) 177=177
    rw [a₀,b₀];decide +kernel
#print axioms runEdge
end
end Screen.Coast.GapPass
