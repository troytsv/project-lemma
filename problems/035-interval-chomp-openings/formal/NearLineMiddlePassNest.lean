import NearLineMiddlePassField
import Separate

namespace NearPass
open Interval NearRim
noncomputable section
variable {a c x i : Nat} {P : Board}

def closed (a c : Nat) := Front a c (first a c) 0
def ground (a : Nat) (P : Board) := pop P 0 a
def above (a : Nat) (P : Board) := pop P a (2*a)
def centered (a c b : Nat) (P : Board) := ∀ z, P z → z<a ∨ (z<2*a ∧ D a c b z)
def nested (a c : Nat) (P : Board) := ∀ z, P z → z<2*a+1-c

theorem ground_one (xlt : x<a) (p : P x) (c : Nat) :
    ground a (cut a c P x) + 1 = ground a P := dPop (by omega) (by omega) xlt p

theorem ground_zero (xge : a≤x) (c : Nat) (P : Board) :
    ground a (cut a c P x) = ground a P := cPop (by omega) (.inr xge)

variable {b : Nat}

theorem oddGround (l : b<a) (i : first a c b) (g : closed a c P) (h : centered a c b P)
    (u : ground a P % 2 = 1) :
    ∃ x, P x ∧ x<a ∧ ground a (cut a c P x)%2=0 ∧ above a (cut a c P x)=0 := by
  by_cases v : P b
  · refine ⟨b,v,by omega,?_,pop0 ?_⟩
    · have := ground_one l v c; omega
    intro z l _ p
    have := h _ p.1
    exact p.2 ((this.resolve_left (by omega)).2)
  obtain ⟨x,_,v0,p⟩ := popPoint (show pop P 0 a ≠ 0 by unfold ground at u; omega)
  refine ⟨x,p,v0,?_,pop0 ?_⟩
  · have := ground_one v0 p c; omega
  intro z l _ q
  have := h _ q.1
  exact v (g.2.2 z q.1 _ i (this.resolve_left (by omega)).2)

theorem center (l : b<a) (i : first a c b) (g : closed a c P) (h : centered a c b P) :
    Loss a c off P ↔ ground a P%2=0 ∧ above a P%2=0 := by
  induction e : count P (2*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    have child (x : Nat) (p : P x) :
        Loss a c off (cut a c P x) ↔ ground a (cut a c P x)%2=0 ∧ above a (cut a c P x)%2=0 :=
      ih _ (e ▸ dropSize a c p _ (by have := h _ p; omega)) (g.cutAt (Nat.zero_le x))
        (fun z t => h _ t.1) rfl
    rw [recursion]
    constructor
    · rintro ⟨_,no⟩
      have l : ground a P%2=0 := by
        by_cases b : ground a P%2=0
        · exact b
        obtain ⟨x,p,_,u,v⟩ := oddGround l i g h (by omega)
        exact False.elim (no ⟨_,p,(child x p).mpr ⟨u,by rw [v]⟩⟩)
      refine ⟨l,?_⟩
      by_cases b : above a P%2=0
      · exact b
      obtain ⟨x,u,v,p⟩ := popPoint (show pop P a (2*a) ≠ 0 by unfold above at b;omega)
      have d := dPop (a:=a) (c:=c) (by omega) u v p
      exact False.elim (no ⟨_,p,(child x p).mpr ⟨by rw [ground_zero u]; exact l,
        by unfold above at *; omega⟩⟩)
    rintro ⟨u,v⟩
    refine ⟨fun t=>t,?_⟩
    rintro ⟨x,p,t⟩
    obtain ⟨k,j⟩ := (child x p).mp t
    by_cases b : x<a
    · have := ground_one b p c; omega
    have := h _ p
    have := dPop (a:=a) (c:=c) (l:=a) (r:=2*a) (by omega) (by omega) (by omega) p
    unfold above at *
    omega

theorem nest (s : Size a c) (g : closed a c P) (h : nested a c P) :
    Loss a c off P ↔ ground a P%2=0 ∧ above a P%2=0 := by
  have := s.width; have := s.offset
  apply center (b:=0) (by omega) (.inl (by omega)) g
  intro z p
  have := h _ p
  unfold D; omega

#print axioms center
#print axioms nest
end
end NearPass
