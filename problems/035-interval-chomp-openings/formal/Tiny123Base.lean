import RegionCount
import Pairs
namespace Interval.Tiny
noncomputable section
variable {a b x y u v r m : Nat} {P Q : Board}
set_option maxHeartbeats 1200000

def Safe (a : Nat) (P : Board) := P (a-3) → ∃ t, t<a-3 ∧ P t

inductive Calm (a : Nat) : Board → Prop where
  | play {P : Board} (safe : Safe a P) (R : ∀ x, P x → Nat)
      (legal : ∀ x p, cut a 3 P x (R x p))
      (again : ∀ x p, Calm a (duo a 3 P x (R x p))) : Calm a P

def Return (a : Nat) (P : Board) (x : Nat) : Prop :=
    ∃ y, cut a 3 P x y ∧ Calm a (duo a 3 P x y)

theorem defend (g : Safe a P) (h : ∀ x, P x → Return a P x) : Calm a P :=
  .play g (fun x p=>Classical.choose (h x p))
    (fun x p=>(Classical.choose_spec (h x p)).1)
    (fun x p=>(Classical.choose_spec (h x p)).2)

theorem Calm.safe (w : Calm a P) : Safe a P := by
  cases w with | play safe _ _ _ => exact safe

theorem Calm.loss (w : Calm a P) : Loss a 3 off P := by
  induction w with
  | play _ _ h _ ih => exact .all id (fun x p=>.pick (h x p) (ih x p))

structure Size (a r : Nat) : Prop where
  low : 10≤a
  parity : a%2=0
  row : r=a ∨ r=a-2

def High (a : Nat) (P : Board) := fun z => P (2*a+1+z)
def Full (a r : Nat) (P : Board) := ∀ z, z≤2*a → (P z ↔ z<r ∨ a≤z)
def Holds (a : Nat) (P : Board) := P (4*a-3) → P (2*a+1)

theorem Holds.keep (h : Holds a P) (l : 10≤a) (x : Nat) : Holds a (cut a 3 P x) := by
  intro p
  exact ⟨h p.1,fun d=>p.2 (D.trans d (by unfold D;omega))⟩

def Start (a r : Nat) (P : Board) := Full a r P ∧ Safe a (High a P) ∧ Holds a P
def Local (a r : Nat) := ∀ P, Start a r P → ∀ x, P x → x≤2*a → Return a P x

theorem Start.safe (s : Size a r) (h : Start a r P) : Safe a P := by
  have :=s.low;have :=s.row
  exact fun _=>⟨0,by omega,(h.1 _ (by omega)).mpr (by omega)⟩

theorem shiftD (a b x y : Nat) : D a 3 (b+x) (b+y) ↔ D a 3 x y := by unfold D;omega

theorem shiftPlay (a x : Nat) (P : Board) :
    High a (cut a 3 P (2*a+1+x)) = cut a 3 (High a P) x := by
  funext y;apply propext;unfold High cut;rw [shiftD]

theorem Full.after (h : Full a r P) (x : Nat) : Full a r (cut a 3 P (2*a+1+x)) := by
  intro z b
  unfold cut;rw [and_iff_left,h z b]
  unfold D;omega

theorem layer (s : Size a r) (ll : Local a r)
    (f : Full a r P) (g : Holds a P) (w : Calm a (High a P)) : Calm a P := by
  generalize e : High a P=Q at w
  induction w generalizing P with
  | @play Q safe R legal again ih =>
    have h : Start a r P := ⟨f,by rwa [e],g⟩
    apply defend (h.safe s)
    intro x p
    by_cases b : x≤2*a
    · exact ll P h x p b
    obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a+1≤x)
    have q : Q t := by rw [←e];exact p
    have l:=legal t q
    rw [←e,←shiftPlay] at l
    refine ⟨2*a+1+R t q,l, ih t q ((f.after t).after _) ((g.keep s.low _).keep s.low _) ?_⟩
    rw [duo,duo,shiftPlay,shiftPlay,e]

theorem infinite (s : Size a a) (ll : Local a a) : Calm a allPts := by
  have h : Start a a allPts := ⟨fun _ _=>iff_of_true trivial (by omega),
    fun _=>⟨0,by have:=s.low;omega,trivial⟩,fun _=>trivial⟩
  apply defend (h.safe s)
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro p
    by_cases b : x≤2*a
    · exact ll _ h x p b
    obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a+1≤x)
    obtain ⟨y,l,w⟩:= ih t (by omega) trivial
    refine ⟨2*a+1+y,⟨trivial,mt (shiftD ..).mp l.2⟩,
      layer s ll ((h.1.after t).after _) ((h.2.2.keep s.low _).keep s.low _) ?_⟩
    rw [duo,shiftPlay,shiftPlay]
    exact w

#print axioms infinite
end
end Interval.Tiny

