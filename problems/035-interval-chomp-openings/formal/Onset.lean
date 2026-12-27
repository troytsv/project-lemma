import PairedCut
import Global

namespace Interval
open JournalSix
namespace Onset
variable {c a p q d e : Nat}

def startsAt (c t : Nat) : Prop :=
  ∀ a, c<a → t≤a → ∀ x, Physical.start a c x ↔ forecast a c x

def correctFrom (c t : Nat) : Prop :=
  ∀ a, c<a → t≤a → (Wins a c .A (S a c) ↔ winner a c)

def low (c a : Nat) : Prop :=
  partialCut a c (13*a+1-2*c) (Physical.Board a c)

def boundary : Prop := ∀ c, 6≤c → c%2=0 → low c (4*c-4)

theorem previous (size : 6≤c) (ev : c%2=0) (eq : a+4=4*c) (s : low c a) :
    Wins a c .B (S a c) ∧ winner a c ∧ ¬ ∃ x, Physical.start a c x := by
  have b := tailOff (b:=13*a+1-2*c) (a:=a) (c:=c)
    (by unfold Region; omega) (by omega) (.inr ev) (by omega) s
  refine ⟨b,by unfold winner; omega,?_⟩
  rintro ⟨x,v⟩
  obtain ⟨t,n,w⟩ := (Physical.equiv (by omega)).mpr v
  exact exclusive b (.choose x t n w)

theorem sharpAt (law : ∀ a, 4*c≤a+3 → ∀ x, opening a c x ↔ forecast a c x) (size : 6≤c) (ev : c%2=0)
    (s : low c (4*c-4)) (t : Nat) :
    (correctFrom c t ↔ 4*c≤t+3) ∧ (startsAt c t ↔ 4*c≤t+3) := by
  have prev := previous size ev (by omega) s
  have f : correctFrom c t → 4*c≤t+3 := by
    intro r
    by_cases u : 4*c≤t+3
    · exact u
    exact False.elim (exclusive prev.1 ((r (4*c-4) (by omega) (by omega)).mpr prev.2.1))
  refine ⟨⟨f,?_⟩,⟨?_,?_⟩⟩
  · intro le a lt atLeast
    exact resultOfList (by omega) lt (law a (by omega))
  · intro r
    apply f
    intro a lt atLeast
    exact resultOfList (by omega) lt fun x => (Physical.equiv lt).trans (r a lt atLeast x)
  · intro le a lt atLeast x
    exact (Physical.equiv lt).symm.trans (law a (by omega) x)

theorem sharp (law : classification) (size : 6≤c) (ev : c%2=0)
    (s : low c (4*c-4)) (t : Nat) :
    (correctFrom c t ↔ 4*c≤t+3) ∧ (startsAt c t ↔ 4*c≤t+3) :=
  sharpAt (fun a u=>law a c (by omega) (by omega) u) size ev s t

/-- The affine condition can ignore any bounded set of offsets. -/
def eventual (p q d e : Nat) : Prop :=
  ∃ n, ∀ a c, n≤c → c<a → c%2=0 → a%2=0 → p*c+d≤q*a+e →
    (Wins a c .A (S a c) ↔ winner a c)

theorem slopeAt (law : ∀ a c, 10≤c → c%2=0 → a%2=0 → 4*c≤a+3 →
    ∀ x, opening a c x ↔ forecast a c x)
    (edge : ∀ c, 10≤c → c%2=0 → low c (4*c-4)) (den : 0<q) :
    eventual p q d e ↔ 4*q<p ∨ (4*q=p ∧ e<4*q+d) := by
  constructor
  · rintro ⟨n,h⟩
    let k := 2*(n+4*q+d+6)
    have z : k%2=0 := by unfold k; omega
    have big : n+4*q+d+6≤k := by unfold k; omega
    have b := previous (by omega) z (by omega) (edge k (by omega) z)
    have ne : ¬ p*k+d≤q*(4*k-4)+e := fun g =>
      exclusive b.1 ((h _ k (by omega) (by omega) z (by omega) g).mpr b.2.1)
    rw [Nat.mul_sub,← Nat.mul_assoc q 4 k, Nat.mul_comm q 4] at ne
    rcases Nat.lt_trichotomy (4*q) p with u|u|u
    · exact .inl u
    · rw [u] at ne
      exact .inr ⟨u,by omega⟩
    have g := Nat.mul_le_mul_right k (show p+1≤4*q from u)
    rw [Nat.add_mul, Nat.one_mul] at g
    omega
  · intro h
    refine ⟨e+10,?_⟩
    intro a c size lt ec ea b
    apply resultOfList (by omega) lt
    apply law _ _ (by omega) ec ea
    by_cases ok : 4*c≤a+3
    · exact ok
    have g := Nat.mul_le_mul_left q (show a+4≤4*c by omega)
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm q 4] at g
    rcases h with u|⟨u,v⟩
    · have j := Nat.mul_le_mul_right c (show 4*q+1≤p from u)
      rw [Nat.add_mul,Nat.one_mul] at j
      omega
    rw [u] at g
    omega

theorem slope (law : classification) (edge : boundary) (den : 0<q) :
    eventual p q d e ↔ 4*q<p ∨ (4*q=p ∧ e<4*q+d) :=
  slopeAt (fun a c _ _ _ b=>law a c (by omega) (by omega) b)
    (fun c _ e=>edge c (by omega) e) den

#print axioms sharpAt
#print axioms slopeAt
#print axioms previous
#print axioms sharp
#print axioms slope
end Onset
end Interval


