import PivotG
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

abbrev F (a c r d m s : Nat) := FieldG a c r d m s
abbrev GRow (a c d : Nat) := Front a c (inner a d) 0
abbrev Full (a c d : Nat) := Front a c (inner a d) a
abbrev win (a c d m : Nat) := goodAt a c (bell d m)
abbrev lost (a c d m : Nat) := Loss a c (bell d m)
def leftN (m : Nat) (P : Board) := pop P 0 (m-1)
def rightN (d m : Nat) (P : Board) := pop P (d-m) (d+1)

theorem bottom (g : F a c r d m s) (f : Full a c d P) : bot a P=d+5 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have e : pop P 0 (d+2) = d+2 := by
    rw [popfull (fun j _ h=>f.2.1 _ (by omega) (.inl h)), Nat.sub_zero]
  have u : pop P (d+2) a=3 := by
    have eq : pop P (d+2) a=pop (fun _=>True) (a-3) a := by
      apply Gap.intervalPop _ _ (by omega) (by omega)
      intro z h l
      refine ⟨fun p=>⟨True.intro,(f.1 _ p).resolve_left (by omega),l⟩,fun v=>f.2.1 _ l (.inr v.2.1)⟩
    rw [eq,popfull (fun _ _ _=>True.intro)]; omega
  unfold bot
  rw [Gap.add _ (j:=d+2) (by omega) (by omega),e,u]

theorem shut (j : m-1≤i) (v : i<d-m) (h : P i) : ¬bell d m P :=
  fun z=>z.2.1 i j v h

theorem endOff (h : ¬P (d+1)) : ¬bell d m P := fun z=>h z.2.2.2

theorem bareG (_g : F a c r d m s) (size : ∀ z, P z → z<a) :
    lost a c d m P ↔ ¬bell d m P ∧ bot a P%2=0 := by
  induction n : bot a P using Nat.strongRecOn generalizing P with
  | ind k ih =>
    have step (x) (p : P x) : lost a c d m (cut a c P x) ↔
        ¬bell d m (cut a c P x) ∧ bot a (cut a c P x)%2=0 := by
      have := bd (size _ p) p c
      exact ih _ (by omega) (fun y v => size _ v.1) rfl
    rw [lost,recursion]
    apply and_congr_right; intro m0
    constructor
    · intro w
      by_cases h : k%2=0
      · exact h
      obtain ⟨x,p,e⟩ : ∃ x, P x ∧ ¬cut a c P x (d+1) := by
        by_cases u : P (d+1)
        · exact ⟨_,u,fun t=>t.2 (.inl rfl)⟩
        unfold bot at n
        obtain ⟨x,_,l,p⟩ := popPoint (P:=P) (l:=0) (r:=a) (by omega)
        exact ⟨x,p,fun t=>u t.1⟩
      have := bd (size _ p) p c
      exact False.elim (w ⟨x,p,(step _ p).mpr ⟨endOff e,by omega⟩⟩)
    rintro e ⟨x,p,h⟩
    have := (step x p).mp h
    have := bd (size _ p) p c
    omega

end
end EvenG
