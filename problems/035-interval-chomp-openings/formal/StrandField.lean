import StrandChart
import Freeze

namespace Interval.Strand
variable {a c x i j : Nat} {P : Board}

structure Size (a c : Nat) : Prop where
  bound : 10≤c
  even : c%2=0
  line : a+1=3*c

structure Entry (a c i : Nat) : Prop extends Size a c where
  left : 3≤i
  right : i+3≤c
  odd : i%2=1

def field (a c : Nat) := hole (c+1) (a-1)
def mark (a : Nat) (P : Board) :=
  (¬P 0 ∧ P (a-1)) ∨ (P 0 ∧ ((¬P (a-1) ∧ ¬P a) ∨
    (¬(P 1 ↔ P 2) ∧ ¬(P (a-1) ↔ P a) ∧ ¬P (a+1) ∧ ¬P (a+2))))

def alert (u : Nat) : Bool :=
  let b := u.testBit
  (!b 0 && b 3) || (b 0 && ((!b 3 && !b 4) ||
    ((b 1 != b 2) && (b 3 != b 4) && !b 5 && !b 6)))

def anchor (a : Nat) : Board := fun x => x<3 ∨ (a-1≤x ∧ x≤a+2)

theorem markOnly {C : Board} (f : ∀ x, anchor a x → C x) (P : Board) :
    mark a P ↔ mark a (only C P) := by
  have g : ∀ x, anchor a x → (only C P x ↔ P x) :=
    fun x h => ⟨fun z => z.1, fun z => ⟨z,f _ h⟩⟩
  unfold mark
  simp only [g 0 (by unfold anchor;omega), g 1 (by unfold anchor;omega),
    g 2 (by unfold anchor;omega),g (a-1) (by unfold anchor;omega),g a (by unfold anchor;omega),
    g (a+1) (by unfold anchor;omega), g (a+2) (by unfold anchor;omega)]

theorem guard {L : Nat → Nat} {n : Nat} (h : 7≤n)
    (z : L 0=0) (x : L 1=1) (y : L 2=2) (t : L 3=a-1)
    (b : L 4=a) (d : L 5=a+1) (e : L 6=a+2)
    (uniq : ∀ i, i<n → ∀ j, j<7 → L i=L j → i=j)
    (u : Nat) : mark a (pos n L u) ↔ alert u := by
  have g : ∀ j, j<7 → (pos n L u (L j) ↔ u.testBit j) := by
    intro j k
    exact ⟨fun ⟨i,l,p,r⟩ => uniq i l j k r ▸ p,fun p => ⟨j,by omega,p,rfl⟩⟩
  have h0 := g 0 (by decide)
  have h1 := g 1 (by decide)
  have h2 := g 2 (by decide)
  have h3 := g 3 (by decide)
  have h4 := g 4 (by decide)
  have h5 := g 5 (by decide)
  have h6 := g 6 (by decide)
  rw [z] at h0;rw [x] at h1;rw [y] at h2;rw [t] at h3
  rw [b] at h4;rw [d] at h5;rw [e] at h6
  simp only [mark,alert,h0,h1,h2,h3,h4,h5,h6,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',bne_iff_ne]
  simp
  all_goals grind

def core (a c : Nat) : Board := fun x =>
  anchor a x ∨ (c-2≤x ∧ x≤c) ∨ (2*a-2≤x ∧ x≤2*a+2)

def band (l r x : Nat) := l≤x ∧ x<r ∧ x%2=l%2
def leads (a c i x : Nat) :=
  band 3 i x ∨ band (a+3) (a+i) x ∨ band (2*a+3) (2*a+i) x ∨
  band (i+1) (c-2) x ∨ band (2*a-c+1+i) (2*a-2) x

def after (a c i : Nat) := cut a c (field a c) i
theorem shape (s : Entry a c i) (x : Nat) :
    after a c i x ↔ (x≤c ∧ x≠i) ∨ (a-1≤x ∧ x<a+i) ∨ (2*a-c+1+i≤x ∧ x<2*a+i) := by
  obtain ⟨⟨_,_,_⟩,_,_,_⟩ := s
  unfold after cut field hole D;omega
theorem fixed (s : Entry a c i) : only (core a c) (after a c i) = core a c := by
  funext x;apply propext
  unfold only;rw [shape s]
  obtain ⟨⟨_,_,_⟩,_,_,_⟩ := s
  unfold core anchor;omega

#print axioms guard
end Interval.Strand
