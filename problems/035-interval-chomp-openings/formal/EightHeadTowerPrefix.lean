import EightHeadTowerT
namespace Interval.Eight.Tower
open Cube
noncomputable section
variable {a b d e f g h i j k l m n p r t u w x y z : Nat} {s:Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000

theorem prefixPop (l:7≤x) (u:x<a-7):
    Chain.stock a (cut a 8 P x)=pop P (a+6) (a+x) := by
  unfold Chain.stock
  rw [Rim.popAdd _ (j:=a+x) (by omega) (by omega),Rim.cPop (by omega) (by omega),
    pop0 (l:=a+x) (by intro z i j d;have:=d.2;unfold D at this;omega),Nat.add_zero]

theorem upperBound (h:Chain.First a P t) (l:7≤x) (u:x<a-7):
    code (Chain.stock a (cut a 8 P x)) (t-a)∈mayT (kind (Chain.stock a P) (t-a)) := by
  rw [prefixPop l u]
  have b:pop P (a+6) (a+x)≤Chain.stock a P:=monoPop P (by omega)
  by_cases d:Chain.stock a P=0
  · rw [kind,ite_eq_left d,code,ite_eq_left (by omega)];decide
  obtain ⟨i,j,p,gap⟩:=h.resolve_left d
  rw [kind,ite_eq_right d,code]
  by_cases q:Chain.stock a P=1
  · rw [ite_eq_left q]
    split
    · rename_i e
      have r:=(Rim.dPop (a:=a) (c:=8) (l:=a+6) (r:=a+x) (by omega) i (by omega) p)
      rw [ite_eq_right (by omega),show 2-(t-a)%2=2 by omega];decide
    split <;>split <;> simp [mayT] <;>omega
  rw [ite_eq_right q]
  rcases (show 4+2*(Chain.stock a P%2)+(t-a)%2=4 ∨ 4+2*(Chain.stock a P%2)+(t-a)%2=5 ∨
    4+2*(Chain.stock a P%2)+(t-a)%2=6 ∨ 4+2*(Chain.stock a P%2)+(t-a)%2=7 by omega)
    with k|k|k|k <;>rw [k] <;>split <;>simp [mayT] <;>omega

theorem countOne (l:a+6≤t) (p:P t) (gap:∀ z,a+6≤z → z<t → ¬P z):
    pop P (a+6) (t+1)=1 := by
  apply popSingle l (by omega) p
  intro z i j q
  by_cases b:z<t
  · exact False.elim (gap z i b q)
  omega
end
end Interval.Eight.Tower
