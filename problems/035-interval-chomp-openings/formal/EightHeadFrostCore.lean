import EightHeadFrostModes
namespace Interval.Eight.Frost
open Cube
open Rim hiding mark
noncomputable section
variable {a b d e g h i j l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 2100000
set_option maxRecDepth 80000

open Regular
variable (lo:31≤a) (hy:y=2∨y=4) (f:Fibre a y P m w)
include lo hy f

theorem countAfter (l:y+7≤x) (u:x<a-6+y) : 3≤pop (cut a 8 P x) 6 (a-16) := by
  have d:=many lo hy f
  have p:=f.core _ l u
  by_cases t:x<a-16
  · have :=dPop (a:=a) (c:=8) (l:=6) (by omega) (by omega) t p;omega
  rw [cPop (by omega) (by omega)]
  omega

variable (o:a%2=1) (hg:g=3∨g=4)
include o hg
theorem middle_ok (l:y+7≤x) (u:x<a-7) :
    goodAt a 8 (mark a g) P x ↔ (choose y (one g y) (zero g y)).testBit m := by
  have p:=f.core _ l (by omega:x<a-6+y)
  have k:=odd_ok lo hy f o
  obtain ⟨_,q,t,_⟩:=sample hg hy m
  obtain ⟨_,b,c,_⟩:=small hg hy
  have r:=dPop (a:=a) (c:=8) (l:=6) (by omega) (by omega) u p
  rw [goodAt,and_iff_right p,choose_ok f.ms c b,←q,←t]
  have view:=(viewPack lo hy f).center lo (by omega) u
  have roof:=roof_after hy f l (by omega)
  have count:=countAfter lo hy f l (by omega)
  simp only [k]
  split <;>exact result lo hg view roof count (by omega)

omit o in
theorem edge_mask (d:Nat) (p:pop P 6 (a-7)%2=d):
    (either (fun i=>lift 19 (6+i) (last g d)) (y+1)).testBit (pack y (m%2^11)) ↔
      ∃ x,a-7≤x ∧ x<a-6+y ∧ goodAt a 8 (mark a g) P x := by
  have v:=viewPack lo hy f
  have hit (i) (t:i<y+1):
      (lift 19 (6+i) (last g d)).testBit (pack y (m%2^11)) ↔
      goodAt a 8 (mark a g) P (a-7+i) := by
    have eq:cell a (6+i)=a-7+i:=by rw [cell,ite_eq_right (by omega)];omega
    have b:=f.core (a-7+i) (by omega) (by omega)
    have e:=(v.sees (by omega) eq).mpr b
    have r:=v.hit lo (by omega) e
    rw [eq,child,ite_eq_right (by omega)] at r
    rw [lift_ok (by omega) v.small,Bool.and_eq_true,and_iff_right e,goodAt,and_iff_right b]
    exact (result lo hg r (roof_after hy f (by omega) (by omega))
      (countAfter lo hy f (by omega) (by omega)) (by rw [cPop (by omega) (by omega)];exact p)).symm
  rw [some_eq]
  constructor
  · rintro ⟨i,t,b⟩;exact ⟨_,by omega,by omega,(hit i t).mp b⟩
  rintro ⟨x,l,u,b⟩;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;exact ⟨i,by omega,(hit i (by omega)).mpr b⟩

theorem edges_ok :
    (choose y (pick0 g y) (pick1 g y)).testBit m ↔
      ∃ x,a-7≤x ∧ x<a-6+y ∧ goodAt a 8 (mark a g) P x := by
  obtain ⟨_,_,_,q,t⟩:=sample hg hy m
  obtain ⟨_,_,_,b,c⟩:=small hg hy
  have k:=odd_ok lo hy f o
  rw [choose_ok f.ms b c,←q,←t]
  simp only [k]
  split <;>exact edge_mask lo hy f hg _ (by omega)
end
end Interval.Eight.Frost
