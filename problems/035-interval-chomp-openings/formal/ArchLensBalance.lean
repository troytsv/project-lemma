import ArchLensCross
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Lens
open Profile CapeRead Relay Cape Mast
set_option maxHeartbeats 1800000
def reflect (a k j : Nat) (P : Pos) :=
  rear a k P%2=front a j P%2 ∧ (info a k P (j+1)).wins=false

def Mirrors (a c k n : Nat) := ∀ {P : Pos} {j : Nat}, Tray a c k n j P →
  ∀ v : Bool, Loss a c off (board a c P v) ↔ v=false ∧ (info a k P (j+1)).wins=true

theorem Tray.topCount (s : Size a c k n) (h : Tray a c k n j P) :
    rear a k P=pop P (3*a+k+(j+1)) (4*a) := by
  have :=s.sum;have :=s.offset;have :=h.lo;have :=h.hi;have :=s.wide
  unfold rear
  rw [Rim.popAdd P (by omega : 3*a+k+1≤3*a+k+(j+1)) (by omega : 3*a+k+(j+1)≤4*a),
      pop0 (by intro y l r p;have :=(h.first _ (by omega) (by omega)).mp p;omega),Nat.zero_add]

theorem Tray.room (s : Size a c k n) (o : n%2=1) (h : Tray a c k n j P)
    (q : rear a k P%2=1) (u : (info a k P (j+1)).wins=false) : j+2<n := by
  have :=s.sum;have :=s.offset;have :=h.hi;have :=h.even
  by_cases e:j+2<n
  · exact e
  rw [h.topCount s] at q
  have b:(info a k P (j+1)).wins=true:=hit.mpr ⟨q,by intro y d t _ _;simp;omega,
    by intro y d t _ _;simp;omega⟩
  rw [u] at b;contradiction

theorem Tray.pass (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1) (f : Foundation a c k n)
    (g : Portable a c k n) (v : Mirrors a c k n) (h : Tray a c k n j P)
    (q : reflect a k j P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big;have :=h.lo;have :=h.hi
  obtain ⟨b,c₁⟩:=q
  by_cases e : rear a k P%2=0
  · exact h.evenPair s o w f g e (by omega)
  have z:=h.room s o (by omega) c₁
  refine .all id ?_
  intro x p
  by_cases a₁:x<2*a
  · exact h.gens s o w f g a₁ p
  by_cases a₂:x=2*a
  · subst x;have r:=h.left s o;exact .pick r.2.1 r.2.2
  by_cases a₃:x≤2*a+k+1
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a≤x)
    exact h.midMove s o w f p (by omega) (by omega)
  by_cases a₄:x<2*a+k+n
  · have r:=middle s o h.toReady
      ((h.row _ (by omega) (by omega)).mpr (by omega))
      ((h.first _ (by omega) (by omega)).mpr (by omega))
      (fun i l r=>(h.row _ (by omega) r).mpr (by omega)) (by omega) a₄
    exact .pick r.2.1 r.2.2
  by_cases a₅:x≤3*a
  · obtain ⟨t,rfl⟩:∃ t:Bool,x=pivot a t := by
      rcases show x=3*a ∨ x+1=3*a by omega with u|u
      · exact ⟨false,u⟩
      exact ⟨true,by simp [pivot];omega⟩
    exact (Interval.total (cutBound a c (pivot a t) P)).resolve_right
      (fun q=>Bool.false_ne_true (c₁.symm.trans ((v h t).mp q).2))
  by_cases a₆:x<3*a+k+1
  · have r:=h.mark s o z (by omega : 3*a<x) ((h.first _ (by omega) (by omega)).mp p)
    exact .pick r.2.1 r.2.2
  obtain ⟨u,t,d⟩:=h.trim s (by omega) p
  apply u.mismatch s o w f g
  split at t <;> split at d <;> omega

theorem Tray.exact (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1) (f : Foundation a c k n)
    (g : Portable a c k n) (v : Mirrors a c k n) (h : Tray a c k n j P) :
    Loss a c off P ↔ reflect a k j P := by
  refine ⟨fun p=>⟨?_,?_⟩,h.pass s o w f g v⟩
  · exact Classical.byContradiction fun e=>Interval.out p (h.mismatch s o w f g e)
  cases q:(info a k P (j+1)).wins
  · rfl
  exact False.elim ((Interval.recursion.mp p).2
    ⟨pivot a false,h.pivotOn s false,(v h false).mpr ⟨rfl,q⟩⟩)
#print axioms Tray.exact
end Lens
end
end Current.Wide.Arch

