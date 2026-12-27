import CrestPass
namespace Current.Wide.Arch.CrestPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

namespace Incline

def bound : List (Nat × Nat) := [(16,0),(7,1),(14,1),(15,2),(16,2)]

theorem advanced :
    (lead.all fun p=>slots.all fun u=>slots.all fun v=>
      let d := p.2 + space u.q + space v.q
      if d ≤ 2 then decide ((shrink u v p.1,d) ∈ lead ∧ shrink u v p.1 ≠ 3)
      else true) = true := by decide +kernel

theorem enter :
    (lead.all fun p=> if p.1 ≠ 3 then decide ((beginAt lit p.1,p.2) ∈ bound)
      else true) = true := by decide +kernel

theorem headB :
    (bound.all fun p=>glyphs.all fun u=>glyphs.all fun v=>glyphs.all fun w=>
      [0,2].all fun t=>
        let d := p.2 + space v.h + gap w
        if d ≤ t ∧ u.h=false ∧ u.q=v.q then decide ((openAt u v w p.1,t-d) ∈ inner false)
        else true) = true := by decide +kernel

theorem next {u v : Slot} (h : (s,b) ∈ (3,0)::lead) (eu : u ∈ slots) (ev : v ∈ slots)
    (t : b + space u.q + space v.q ≤ 2) :
    (shrink u v s,b + space u.q + space v.q) ∈ lead ∧
      ((s,b) ∈ lead → shrink u v s ≠ 3) := by
  refine ⟨stepOut h eu ev t,fun z=>?_⟩
  have w := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp advanced _ z) _ eu) _ ev
  rw [ite_eq_left t,decide_eq_true_eq] at w
  exact w.2

theorem entry {u v w : Joint} (h : (s,b) ∈ bound) (hu : u ∈ glyphs)
    (hv : v ∈ glyphs) (hw : w ∈ glyphs) (hn : u.h=false) (link : u.q=v.q)
    (d : b + space v.h + gap w + x ∈ ([0,2] : List Nat)) :
    (openAt u v w s,x) ∈ inner false := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp headB _ h) _ hu) _ hv) _ hw) _ d
  rw [ite_eq_left (And.intro (Nat.le_add_right _ _) ⟨hn,link⟩),decide_eq_true_eq,Nat.add_sub_cancel_left] at t
  exact t

theorem descend (r : Nat) (h : (s,b) ∈ (3,0)::lead) (start : r≤1 → (s,b) ∈ lead)
    (again : r=0 → s≠3) (missing : slot a P (n+1)=lit)
    (f : ∀ j, n<j → j≤n+(1+2*r) → slot a P j ∈ slots)
    (l : b + pop (hole a P) (n+2) (n+(1+2*r)+1) ≤ 2) :
    (outside n (slot a P) r s,b + pop (hole a P) (n+2) (n+(1+2*r)+1)) ∈ bound := by
  induction r generalizing s b with
  | zero =>
    rw [outside,missing,pop0 (by intro z u v;omega),Nat.add_zero]
    have h' := List.all_eq_true.mp enter _ (start (by omega))
    rw [ite_eq_left (again rfl),decide_eq_true_eq] at h'
    exact h'
  | succ r ih =>
    rw [outside,show n+(1+2*(r+1))+1=n+(1+2*r)+1+1+1 by omega,
      grow _ (by omega),grow _ (by omega)]
    rw [show n+(1+2*(r+1))+1=n+(1+2*r)+1+1+1 by omega,
      grow _ (by omega),grow _ (by omega)] at l
    have h' := next h (f (n+(1+2*r+2)) (by omega) (by omega))
      (f (n+(1+2*r+1)) (by omega) (by omega)) (by
        simp only [slot,spaceInk,← Nat.add_assoc n (1+2*r)]
        omega)
    rw [show b + (pop (hole a P) (n+2) (n+(1+2*r)+1) +
            bit (hole a P) (n+(1+2*r)+1) + bit (hole a P) (n+(1+2*r)+2)) =
        b + space (slot a P (n+(1+2*r+2))).q + space (slot a P (n+(1+2*r+1))).q +
            pop (hole a P) (n+2) (n+(1+2*r)+1) by
        simp only [slot,spaceInk,← Nat.add_assoc n (1+2*r)]
        omega]
    apply ih (List.mem_cons_of_mem _ h'.1) (fun _=>h'.1) (fun _=>h'.2 (start (by omega))) (fun j u v=>f j u (by omega))
    simp only [slot,spaceInk,← Nat.add_assoc n (1+2*r)]
    omega


#print axioms descend
#print axioms entry
end Incline
end
end Current.Wide.Arch.CrestPass
