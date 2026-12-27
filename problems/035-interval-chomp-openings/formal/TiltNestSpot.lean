import TiltNestGarden
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Croft
open UpperShelf
open Screen.Coast
variable {a c k m n r i j h g l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000



theorem spot {F : Nat → Joint} (n : Nat) (b₀ : b=1 ∨ b=3)
    (y : b+2≤g) (e : g%2=1)
    (q : ∀ i,1≤i → i≤3+2*n → F i=if i≤b ∨ i=g then behindH else solid) :
    CrestRead.inside F Profile.right n (if g≤3+2*n then 147 else 460)=1 := by
  induction n with
  | zero =>
    rw [CrestRead.inside,q 3 (by omega) (by omega),q 2 (by omega) (by omega),q 1 (by omega) (by omega),
      ite_eq_left (by omega : 1≤b ∨ 1=g)]
    by_cases w:g=3
    · rw [ite_eq_left (by omega : 3≤b ∨ 3=g),ite_eq_right (by omega : ¬(2≤b ∨ 2=g)),
        ite_eq_left (by omega)]
      decide +kernel
    rw [ite_eq_right (by omega : ¬g≤3+2*0)]
    rcases b₀ with rfl|rfl
    · rw [ite_eq_right (by omega),ite_eq_right (by omega)];decide +kernel
    rw [ite_eq_left (by omega),ite_eq_left (by omega)];decide +kernel
  | succ n ih =>
    rw [CrestRead.inside,q _ (by omega) (by omega),q _ (by omega) (by omega),
        ite_eq_right (by omega : ¬(3+2*n+1≤b ∨ 3+2*n+1=g))]
    refine Eq.trans ?_ (ih (fun _ l r=>q _ l (by omega)))
    apply congrArg
    by_cases z : g≤3+2*n
    · rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left z];decide +kernel
    by_cases r : g≤3+2*(n+1)
    · rw [ite_eq_left (by omega),ite_eq_left r,ite_eq_right z];decide +kernel
    rw [ite_eq_right (by omega),ite_eq_right r,ite_eq_right z];decide +kernel

theorem spotTop {F : Nat → Joint} (n : Nat) (b₀ : b=1 ∨ b=3) (y : b+2≤g)
    (e : g%2=1) (w : g≤3+2*n)
    (q : ∀ i,1≤i → i≤3+2*(n+1) → F i=if i≤b ∨ i=g then behindH else solid) :
    CrestRead.inside F Profile.right (n+1) (crownBlock 16 (lost true))=1 := by
  have p := spot n b₀ y e (fun i l r=>q _ l (by omega))
  rw [ite_eq_left w] at p
  rw [CrestRead.inside,q _ (by omega) (by omega),q _ (by omega) (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega),
    show stride solid solid (crownBlock 16 (lost true))=147 by decide +kernel]
  exact p
#print axioms spotTop

end Croft
end
end Screen.DuoPass.FifthHigh

