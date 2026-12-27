import CrestPassKernel
import ArchRoom
namespace Current.Wide.Arch.CrestPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

def hole (a : Nat) (P : Pos) (i : Nat) := ¬P (3*a+i)

theorem spaceInk (a i : Nat) (P : Pos) :
    space (ink P (3*a+i)) = bit (hole a P) i := by
  by_cases h : P (3*a+i)
  · rw [inkOn.mpr h,bit0 (show ¬hole a P i from fun h'=>h' h)]; rfl
  rw [offB.mpr h,bit1 (show hole a P i from h)]; rfl

theorem grow {l : Nat} (P : Pos) (u : l≤i) :
    pop P l (i+1) = pop P l i + bit P i := by rw [pop,ite_eq_left u]

theorem stepOut {u v : Slot} (h : (s,b) ∈ (3,0)::lead) (eu : u ∈ slots) (ev : v ∈ slots)
    (t : b + space u.q + space v.q ≤ 2) :
    (shrink u v s,b + space u.q + space v.q) ∈ lead := by
  have g := List.all_eq_true.mp advance _ h
  unfold moveCheck at g
  have w := List.all_eq_true.mp (List.all_eq_true.mp g _ eu) _ ev
  simpa only [ite_eq_left t,decide_eq_true_eq] using w

theorem runOut (r : Nat) (h : (s,b) ∈ (3,0)::lead) (start : r=0 → (s,b) ∈ lead)
    (f : ∀ j, n<j → j≤n+(1+2*r) → slot a P j ∈ slots)
    (l : b + pop (hole a P) (n+1) (n+(1+2*r)+1) ≤ 2) :
    (outside n (slot a P) r s,b + pop (hole a P) (n+1) (n+(1+2*r)+1)) ∈ rim := by
  induction r generalizing s b with
  | zero =>
    rw [show n+(1+2*0)+1=n+1+1 by omega,grow _ (by omega),
        pop0 (by intro z u v; omega),Nat.zero_add] at l ⊢
    have u := List.all_eq_true.mp (List.all_eq_true.mp stop _ (start rfl)) _
      (f (n+1) (by omega) (by omega))
    rw [outside]
    simpa only [slot,spaceInk,ite_eq_left l,decide_eq_true_eq] using u
  | succ r ih =>
    rw [outside,show n+(1+2*(r+1))+1=n+(1+2*r)+1+1+1 by omega,
      grow _ (by omega),grow _ (by omega)]
    rw [show n+(1+2*(r+1))+1=n+(1+2*r)+1+1+1 by omega,
      grow _ (by omega),grow _ (by omega)] at l
    have h' := stepOut h (f (n+(1+2*r+2)) (by omega) (by omega))
      (f (n+(1+2*r+1)) (by omega) (by omega)) (by
        simp only [slot,spaceInk,← Nat.add_assoc n (1+2*r)]
        omega)
    rw [show b + (pop (hole a P) (n+1) (n+(1+2*r)+1) +
            bit (hole a P) (n+(1+2*r)+1) + bit (hole a P) (n+(1+2*r)+2)) =
        b + space (slot a P (n+(1+2*r+2))).q + space (slot a P (n+(1+2*r+1))).q +
            pop (hole a P) (n+1) (n+(1+2*r)+1) by
        simp only [slot,spaceInk,← Nat.add_assoc n (1+2*r)]
        omega]
    apply ih (List.mem_cons_of_mem _ h') (fun _=>h') (fun j u v=>f j u (by omega))
    simp only [slot,spaceInk,← Nat.add_assoc n (1+2*r)]
    omega

def remains (a k : Nat) (P : Pos) (i : Nat) :=
  pop (hole a P) 2 (i+1) + pop (hole a P) (k+1) (k+i+1)

theorem follows (a k : Nat) (P : Pos) (l : 1≤i) :
    remains a k P (i+1) = remains a k P i + gap (joint a k P (i+1)) := by
  unfold remains
  rw [grow _ (by omega),grow _ (l:=k+1) (by omega)]
  simp only [gap,joint,Nat.add_assoc (3*a) k,spaceInk,Nat.add_assoc k i]
  omega

theorem runIn {z : Bool} (m : Nat)
    (f : ∀ j, 1≤j → j≤3+2*m → joint a k P j ∈ glyphs)
    (miss : ¬P (3*a+1))
    (h : (s,remains a k P (3+2*m)) ∈ inner z) :
    inside (joint a k P) ⟨true,true,z⟩ m s = 1 := by
  induction m generalizing s with
  | zero =>
    rw [inside]
    apply finalCheck _ (f 3 (by omega) (by omega)) (f 2 (by omega) (by omega))
      (f 1 (by omega) (by omega)) (offB.mpr miss)
    have e : remains a k P 1 = space (joint a k P 1).h := by
      unfold remains
      rw [grow _ (by omega : k+1≤k+1),pop0 (by intro j u v;omega),
        pop0 (by intro j u v;omega)]
      simp only [joint,Nat.add_assoc,spaceInk,Nat.zero_add]
    rw [show 3+2*0=1+1+1 by omega,follows _ _ _ (by omega),follows _ _ _ (by omega),e] at h
    simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h
  | succ m ih =>
    rw [inside]
    apply ih (fun j l u=>f _ l (by omega))
    apply strideCheck _ (f _ (by omega) (by omega)) (f _ (by omega) (by omega))
    rw [show 3+2*(m+1)=3+2*m+1+1 by omega,follows _ _ _ (by omega),
      follows _ _ _ (by omega)] at h
    rw [Nat.add_comm (gap _),← Nat.add_assoc]
    exact h
#print axioms runIn
#print axioms runOut
end
end Current.Wide.Arch.CrestPass
