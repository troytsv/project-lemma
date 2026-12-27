import EightHeadFrostProof
import EightHeadFrost32
import EightHeadFrost34
import EightHeadFrost42
import EightHeadFrost44

namespace Interval.Eight.Frost
open Cube Rim
noncomputable section
variable {a b d e g h i j l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 2100000
set_option maxRecDepth 80000

variable (lo:31≤a) (full:∀ x,x<a+14→P x)
include lo full

theorem allSites (hy:y=2∨y=4) :
    Fibre a y (cut a 8 P y) (2^(12+y)-1) (Jet.digits P (2*a-7+y) 7) := by
  refine ⟨fun p=>p.2 (.inl rfl),?_,?_,Nat.sub_lt (Nat.two_pow_pos _) (by decide),?_,
    Jet.width P _ 7,?_⟩
  · intro z l u;exact ⟨full _ (by omega),by unfold D;omega⟩
  · intro z p;have:=p.2;unfold D at this;omega
  · intro i t
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    have l:=slot_bound lo t
    exact ⟨fun _=>⟨full _ (by omega),by unfold D slot;split <;> split <;> omega⟩,fun _=>t⟩
  intro j t
  rw [Jet.digBit _ _ t,upper,cut,and_iff_left (by unfold D;omega)]

theorem dim (hg:g=3∨g=4) (h:y<6) (u:y≠2) (r:y≠4):
    Regular.mark a g (cut a 8 P y) := by
  have d:=Regular.fireCheck ⟨g-3,by omega⟩ ⟨13,by decide⟩ (Or.inl rfl)
    ⟨y,by omega⟩ (by unfold Regular.flashes;dsimp;omega)
  simp only [show 3+(g-3)=g by omega,show min 6 y=y by omega] at d
  refine (Regular.signals lo hg d ⟨full 8 (by omega),by unfold D;omega⟩ ?_ ?_).mpr rfl
  · intro i t
    have b:=Regular.tag_slot lo i y t
    rw [Regular.tag,ite_eq_left h] at b
    have c:cell a i<a:=by unfold cell;split <;> omega
    rw [cut,and_iff_right (full _ (by omega))]
    unfold D;omega
  intro i t
  rw [cut,and_iff_right (full _ (by omega)),Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  unfold D;omega

theorem fore (o:a%2=1) (hg:g=3∨g=4) (h:y<6) :
    Loss a 8 (Regular.mark a g) (cut a 8 P y) ↔ fire a g P y := by
  by_cases hy:y=2∨y=4
  · obtain ⟨A,c⟩:∃ A,∀ w:Fin 128,accepted g y A w.val=true:=by
      rcases hg with rfl|rfl <;> rcases hy with rfl|rfl
      · exact ⟨_,check32⟩
      · exact ⟨_,check34⟩
      · exact ⟨_,check42⟩
      exact ⟨_,check44⟩
    have f:=allSites lo full hy
    rw [descent lo o hg hy c f,fire]
    exact Bool.eq_iff_iff.mp (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (c ⟨_,f.ws⟩)).2)
  have b:=dim lo full hg h (not_or.mp hy).1 (not_or.mp hy).2
  exact iff_of_false (fun p=>(recursion.mp p).1 b) (by simp [fire,mask,(not_or.mp hy).1,(not_or.mp hy).2])
end
end Interval.Eight.Frost
