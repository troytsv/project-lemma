import GapPassWindState
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

open CrestPass

open DuoPass.FifthHigh
namespace Wind
variable {h v b d : Nat}

variable {u:Nat} {g:Bool}
variable (s:Bounds a c k n) (p:State a c k n h r P)
include s p

omit p in
theorem glyph (q:Sample a c k n P R g u x y z) {j:Nat} (l:1≤j) (d:j≤n)
    {a' b' c' d':Bool} :
    joint a k R j=⟨a',b',c',d'⟩ ↔
    ((g=false ∧ j≠1 ∧ j≠3 ∧ j≠x ∧ j≠y) ↔ a'=true) ∧
    ((g=false ∨ j≠2) ↔ b'=true) ∧
    ((P (3*a+k+j) ∧ j≠z ∧ (g=false ∨ 2<j)) ↔ c'=true) ∧
    (j≤u ↔ d'=true) := by
  have :=s.l;have :=s.w
  have eq (i:Nat) (v:Bool) : ink R i=v ↔ (R i ↔ v=true):=by cases v <;> simp [onB,offB]
  simp only [joint,Joint.mk.injEq,eq]
  rw [q.q j (by omega),q.d j (by omega),q.hcol j l d,q.ncol j l d]

theorem State.upperGlyph (q:Sample a c k n P R g u x y z)
    (j:Nat) (w:r<j) (l:j≤n) (ex:x≤r) (ey:y≤r) (v:u≤r) :
    joint a k R j=if g then lastN else thin := by
  have :=p.idx
  have :=s.l
  have bound:5≤r:=by
    by_cases w:h≤3
    · have :=(p.tiny w).1;omega
    omega
  cases g <;> simp [lastN,thin,glyph s q (by omega) l,p.upper j w l] <;> omega

theorem State.band (j:Nat) (l:5≤h) (v:h<j) (u:j≤r) (e:j%2=1) :
    (P (3*a+k+j) ∧ P (3*a+k+(j-1))) ∨ (¬P (3*a+k+j) ∧ ¬P (3*a+k+(j-1))) := by
  have :=s.l
  rw [p.blend l j v u e];exact Classical.em _ |>.elim (fun b=>.inl ⟨b,b⟩) (fun b=>.inr ⟨b,b⟩)

#print axioms glyph
end Wind
end
end Screen.Coast.GapPass
