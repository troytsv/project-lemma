import FinalShelfBody
import ArchRelayExits
import DuoPassPositive
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000


def Clear (a c k : Nat) (P : Board) (x : Nat) :=
  ∃ y, cut a c P x y ∧ (∀ z, 4*a+k+1≤z → z<5*a → D a c x z ∨ D a c y z) ∧
        Loss a c off (duo a c P x y)

theorem generator (s : Bounds a c k m) (u : Base a c k m j P)
    (l : 2*a+k+2≤x) (r : x<3*a-2) : Clear a c k P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.odd;have :=s.e
  have g (z) (b : 2*a≤z) (h : z<3*a-1) : P z :=
    (u.row _ b (by omega)).mpr (by omega)
  have d : cut a c P x (2*a) := ⟨g _ (by omega) (by omega),by unfold D;omega⟩
  have p : cut a c P x (3*a-2) := ⟨g _ (by omega) (by omega),by unfold D;omega⟩
  have f : cut a c P x (3*a) := ⟨u.q,by unfold D;omega⟩
  have v :=popDrop (Q:=cut a c P x) l (by omega : x<3*a-1) (g _ (by omega) (by omega)) (by
    intro y i h; unfold cut D; apply and_congr_right; intro;omega)
  rw [popfull (fun z b h => g z (by omega) h)] at v
  have t : goodAt a c off (cut a c P x) (a+1) := by
    refine Relay.generator s.toSize (u.f.keep s.toSize (by omega)) (d:=false) (e:=true)
      ?_ ?_ ?_ (by rw [bit1 f];decide)
    · intro y i h _ e
      have w : y=2*a := by
        by_cases z : 2*a<y
        · exact False.elim (e _ (by omega) z d)
        omega
      simp;omega
    · intro y i h py e
      have := (u.row _ (by omega) h).mp py.1
      have w : y=3*a-2 := by
        by_cases z : y<3*a-2
        · exact False.elim (e _ z (by omega) p)
        omega
      simp;omega
    refine ⟨by omega,by omega,?_,?_,?_⟩
    · rw [Rim.popAdd _ (j:=3*a-1) (by omega) (by omega), pop0 (l:=3*a-1) (by
        intro z b h pz;have := (u.row _ (by omega) h).mp pz.1;omega)]
      rw [show 2*a+k+(1+1)=2*a+k+2 by omega,Nat.add_zero]
      omega
    · rw [Nat.add_zero,popSingle (Nat.le_refl _) (by omega : 2*a<2*a+1) d
        (by intro;intros;omega)]
      rfl
    rw [pop0 (by intros;omega)]
    rfl
  exact ⟨_,t.1,fun _ _ _ => .inr (by unfold D; omega),t.2⟩

theorem holeGain {r : Nat} (l₀ : l≤x) (r₀ : x<r) (p : P (3*a+x))
    (h : ∀ z, l≤z → z<r → (Q (3*a+z) ↔ P (3*a+z) ∧ z≠x)) :
    pop (CrestPass.hole a P) l r + 1 = pop (CrestPass.hole a Q) l r := by
  apply popDrop l₀ r₀
  · unfold CrestPass.hole;rw [h x l₀ r₀];simp
  intro z i j
  unfold CrestPass.hole; rw [h z i j]
  by_cases z=x
  · subst z;simp [p]
  simp [*]

theorem holeEq {r : Nat} (h : ∀ z, l≤z → z<r → (Q (3*a+z) ↔ P (3*a+z))) :
    pop (CrestPass.hole a Q) l r = pop (CrestPass.hole a P) l r :=
  popEq (fun z i j => not_congr (h z i j))

#print axioms generator

end UpperShelf
end
end Screen.DuoPass.FifthHigh
