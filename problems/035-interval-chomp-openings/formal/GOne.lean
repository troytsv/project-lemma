import GLate
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def shield (d m : Nat) (P : Board) :=
  (∀ j, m-1≤j → j<d-m → ¬P j) ∧ rightN d m P%2=0 ∧ P (d+1)

theorem bellIff : bell d m P ↔ leftN m P%2=1 ∧ shield d m P := Iff.rfl

theorem noTail (g : F a c r d m s) (h : x<m-1) :
    shield d m (cut a c P x) ↔ shield d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have keep (i : Nat) (l : m-1≤i) (u : i≤d+1) : cut a c P x i ↔ P i :=
    and_iff_left (by unfold D; omega)
  have k : rightN d m (cut a c P x)=rightN d m P :=
    popEq (fun _ l u=>keep _ (by omega) (by omega))
  unfold shield
  rw [k,keep _ (by omega) (by omega)]
  exact and_congr_left fun _=>forall_congr' fun _=>imp_congr_right fun l=>imp_congr_right
    fun u=>not_congr (keep _ l (by omega))

abbrev nUpper (a : Nat) (P : Board) := pop P a (2*a)
structure Arm (a c r d m : Nat) (lowSide : Bool) (P : Board) : Prop where
  row : GRow a c d P
  lim : ∀ z, P z → z<2*a
  part : ∀ z, a≤z → P z → if lowSide then z<a+(m-1) else a+r≤z

def armRule (a d m : Nat) (lowSide : Bool) (P : Board) :=
  ¬bell d m P ∧ bot a P%2=nUpper a P%2 ∧
    (bot a P%2=0 ∨ lowSide=true ∧ shield d m P)

variable {bL : Bool}

theorem Arm.small (f : Arm a c r d m bL P) (x) : Arm a c r d m bL (cut a c P x) :=
  ⟨f.row.cutAt (by omega),fun _ p=>f.lim _ p.1,fun _ l p=>f.part _ l p.1⟩

theorem sameUpper (g : F a c r d m s) (f : Arm a c r d m true P) (l : m-1≤x) (u : x<a) :
    nUpper a (cut a c P x)=nUpper a P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  apply popEq
  intro z h k
  refine ⟨And.left,fun p=>⟨p,?_⟩⟩
  have v := f.part z h p
  simp only [ite_true] at v; unfold D; omega

theorem dropU (h : a≤x) (k : x<2*a) (p : P x) :
    nUpper a (cut a c P x)+1=nUpper a P ∧ bot a (cut a c P x)=bot a P := by
  exact ⟨popDrop h k p (fun _ _ l=>and_congr_right fun _=>by unfold D; omega),
    popEq (fun _ _ v=>before (by omega))⟩

end
end EvenG
