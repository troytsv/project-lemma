import ExactPeriod
import ReadTail

namespace Blocks
open Interval
variable {a c b d n x : Nat} {P Q : Board}

def ray (b : Nat) : Board := fun i => b≤i
def block (b n : Nat) : Board := fun i => b≤i ∧ i<b+n

theorem rayQuiet (a c b : Nat) : Silent a c (ray b) b := by
  intro Q h i l w
  have : b≤i := h.1 _ w.1
  omega

theorem shift (a c b n : Nat) :
    Loss a c off (block b n) ↔ Loss a c off (seg n) := by
  have h : Front a c (ray b) b (block b n) := by
    refine ⟨fun _ p => p.1,?_,?_⟩
    · intro _ d e; unfold ray at e; omega
    intro y p x g v; exact ⟨g,by unfold block at p; unfold D at v; omega⟩
  have e : slide b allPts (block b n)=seg n := by
    funext i; apply propext; simp [slide,allPts,seg,block]
  rw [(rayQuiet a c b).gate.equiv h ⟨b+n,fun _ p => p.2⟩,e]

theorem rayLoss (s : Loss a c off allPts) (b : Nat) :
    Loss a c off (ray b) := by
  apply recursion.mpr
  refine ⟨fun h => h,?_⟩
  rintro ⟨x,h⟩
  have e := ((rayQuiet a c b).gate.full (whole ..) (fun k => k)
    (fun j _ => by unfold ray; omega) _).mp h
  obtain ⟨i,_,q⟩ := e
  exact (recursion.mp s).2 ⟨i,q⟩

def forced (a c b : Nat) := ∀ P : Board, (∀ i, i<b → P i) →
  (∀ j, P j → ∀ i, i≤j → Physical.Sum a c (j-i) → P i) →
  ∀ i, i<b → ∃ y, Physical.take a c P i y ∧
    Physical.Lost a c (Physical.take a c (Physical.take a c P i) y)

theorem bridge (r : Region a c) (b : Nat) : forced a c b ↔ Silent a c allPts b := by
  constructor
  · intro g P h i l v
    have d : ∀ y, P y → ∀ x, x≤y → Physical.Sum a c (y-x) → P x := by
      intro y p x k t
      rw [←Physical.monoid r.2.1,member r] at t
      exact h.2.2 _ p x trivial (by unfold D; omega)
    obtain ⟨j,q,w⟩ := g P (fun _ u => h.2.1 _ u trivial) d i l
    rw [CheckTail.agree r] at q w
    rw [CheckTail.agree r] at w
    exact (recursion.mp v.2).2 ⟨j,q,(CheckTail.transfer r _).mp w⟩
  intro g P h k i d
  have z : Front a c allPts b P := by
    refine ⟨fun _ _ => trivial,fun _ u _ => h _ u,?_⟩
    intro y p x _ u
    unfold D at u
    apply k y p x (by omega)
    rw [←Physical.monoid r.2.1,member r]; omega
  have q := (total (cutBound a c i P) (J:=off)).resolve_right
    (fun v => g P z i d ⟨h i d,v⟩)
  cases q with
  | exit t => exact False.elim t
  | @pick _ y e w =>
    rw [CheckTail.agree r]
    exact ⟨y,e,by rw [CheckTail.agree r]; exact (CheckTail.transfer r _).mpr w⟩

#print axioms shift
#print axioms bridge
end Blocks
