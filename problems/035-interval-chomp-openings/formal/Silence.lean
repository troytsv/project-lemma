import Projection

namespace Interval
open JournalSix

def allPts : Board := fun _ => True
def Front (a c : Nat) (P : Board) (b : Nat) : Mark := fun Q =>
  (∀ x, Q x → P x) ∧ (∀ x, x<b → P x → Q x) ∧
  (∀ y, Q y → ∀ x, P x → D a c x y → Q x)

def Silent (a c : Nat) (P : Board) (b : Nat) : Prop :=
  ∀ Q, Front a c P b Q → ∀ x, x<b → ¬goodAt a c off Q x

variable {a c b x y : Nat} {P Q : Board}

theorem D.trans {z : Nat} (h : D a c x y) (j : D a c y z) :
    D a c x z := by
  unfold D at *
  omega

theorem whole (a c b : Nat) (P : Board) : Front a c P b P :=
  ⟨fun _ h => h, fun _ _ h => h, fun _ _ _ h _ => h⟩

theorem Front.cutAt (h : Front a c P b Q) (late : b≤x) :
    Front a c P b (cut a c Q x) := by
  refine ⟨fun t u => h.1 t u.1,fun t lo p => ⟨h.2.1 _ lo p,?_⟩,?_⟩
  · unfold D; omega
  · intro y v z p d
    exact ⟨h.2.2 y v.1 z p d, fun e => v.2 (D.trans e d)⟩

theorem Silent.gate (s : Silent a c P b) :
    Gate a c off b allPts off (Front a c P b) where
  step _ h _ _ _ := Front.cutAt h (by omega)
  test Q h := by
    refine ⟨?_, fun t => False.elim t⟩
    rintro (w|⟨j,n,v⟩)
    · exact w
    have lt : j<b := by
      by_cases u : b≤j
      · exact False.elim (n ⟨j-b,True.intro,by omega⟩)
      omega
    exact s Q h j lt v

theorem tail (b0 : 0<b) (s : Silent a c allPts b) (x : Nat) :
    ¬goodAt a c off allPts x := by
  have eq := s.gate.full (whole ..) (fun t => t) (fun _ _ => True.intro)
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro v
    obtain ⟨i,u,g⟩ := (eq _).mp v
    exact ih i (by omega) g

theorem fullAfter (r : Region a c) (hb : 2*a≤b) (x : Nat) :
    Physical.Board a c (b+x) := by
  unfold Region at r
  exact ⟨by omega,(Physical.monoid r.2.1).mp ((member r _).mpr (.inr (.inr (by omega))))⟩

theorem doubleSilence (r : Region a c) {t : Nat} (hb : 2*a≤b) (ht : 0<t)
    (s : Silent a c (Physical.Board a c) b) (g : Silent a c allPts t) (x : Nat) :
    ¬opening a c x := by
  rw [physicalOpen r,s.gate.full (whole ..) (fun v => v) (fun j _ => fullAfter r hb j)]
  rintro ⟨i,_,u⟩
  exact tail ht g i u

theorem wall (a c : Nat) (hc : 11≤c) (sz : 3*(c-1)≤a) (oa : a%2=0) (oc : c%2=1)
    (s : Silent a c (Physical.Board a c) (7*a+2*c-7))
    (g : Silent a c allPts (2*a+c-4)) (x : Nat) :
    opening a c x ↔ forecast a c x := by
  have z := doubleSilence (by unfold Region; omega) (by omega) (by omega) s g x
  exact iff_of_false z (by unfold forecast; omega)

end Interval

