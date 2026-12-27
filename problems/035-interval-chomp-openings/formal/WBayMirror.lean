import DMarkRoute
import WBayZone
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

open Lens

def O (a p : Nat) (P : Pos) := decide (pop P p (Fan.upper a p)%2=0)

def preview (a p : Nat) (P : Pos) (j : Nat) :=
  Delta.canonical a p (cut a (p+4) P j)

variable {w : List Tile} {l₀ : Script}

structure Probe (a p : Nat) (P : Pos) (i k : Nat) (l : Script) (v : List Tile) : Prop where
  keep : Lens.fixed l
  size : i+Lens.length l=k
  ring : Lens.sound l (Bell.state a i P)=Bell.state a k P
  read : ∀ j, j<p → ∀ u, roll l i j u=run (feed (preview a p P j)) v u

structure Last (a p : Nat) (P : Pos) (i : Nat) (l : Script) (v : List Tile) : Prop where
  keep : Lens.fixed l
  size : i+Lens.length l=p
  ring : Lens.sound l (Bell.state a i P)=Bell.state a p P
  read : ∀ j, j<p → ∀ u, hop Fan.A73 (O a p P) (roll l i j u)=run (feed (preview a p P j)) v u

theorem fixedApp {b : Script} (h : Lens.fixed l₀) (g : Lens.fixed b) :
    Lens.fixed (l₀++b) := by
  intro t k
  rcases List.mem_append.mp k with f|f
  · exact h t f
  exact g t f

variable {v₁ : List Tile} {b₁ : Script}

theorem Probe.more (h : Probe a p P i j l₀ w) (g : Probe a p P j k b₁ v₁) :
    Probe a p P i k (l₀++b₁) (w++v₁) := by
  refine ⟨fixedApp h.keep g.keep,by rw [appendLen,←Nat.add_assoc,h.size,g.size],
      by rw [appendSound,h.ring,g.ring],?_⟩
  intro t m z;rw [appendRoll,h.size,runAppend,h.read t m,g.read t m]

theorem Probe.last (h : Probe a p P i j l₀ w) (g : Last a p P j b₁ v₁) :
    Last a p P i (l₀++b₁) (w++v₁) := by
  refine ⟨fixedApp h.keep g.keep,by rw [appendLen,←Nat.add_assoc,h.size,g.size],
      by rw [appendSound,h.ring,g.ring],?_⟩
  intro t m z;rw [appendRoll,h.size,runAppend,h.read t m,g.read t m]

theorem bitEq {q : Pos} {u : Tile} (e : u.d.site=true) :
    feed q u = Fan.present q u.x := by simp [feed,e,Fan.present]

variable (s : Size a p n g)
include s
theorem frontO (P : Pos) (v : j<p) : Fan.present (preview a p P j) p=O a p P := by
  have := s.low;have := s.wide
  have eq : pop (cut a (p+4) P j) p (Fan.upper a p)=pop P p (Fan.upper a p) := by
    refine popEq (fun z l b=>and_iff_left ?_)
    unfold Fan.upper at b
    unfold D;omega
  apply Bool.eq_iff_iff.mpr
  rw [Fan.present_iff,O,decide_eq_true_eq]
  unfold preview Delta.canonical
  rw [eq]
  unfold Fan.upper;grind only

omit s in
theorem frontR (P : Pos) (u : p<x) (w : x≤2*p+3) (j : Nat) :
    Fan.present (preview a p P j) x=true := by
  exact Fan.present_iff.mpr (.inl ⟨by unfold Fan.top;omega,u⟩)

theorem negSite (P : Pos) (v : j<p) (l : i<3) :
    Fan.present (preview a p P j) (a-3+i)=Fan.present P (a-3+i) ∧
    Fan.present (preview a p P j) (2*a-3+i)=Fan.present P (2*a-3+i) := by
  have := s.low;have := s.wide
  constructor <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [Fan.present_iff,preview,Delta.canonical,Fan.top,Fan.upper,cut,D] <;> grind only

theorem mainSites (h : Whole a p n g P) (v : j<p) (b : i<p) :
    Fan.present (preview a p P j) i=decide (i≠j) ∧
    Fan.present (preview a p P j) (a+i)=(Fan.present P (a+i) && decide (i<j)) ∧
    Fan.present (preview a p P j) (2*a+i)=(Fan.present P (2*a+i) && decide (i<j)) ∧
    Fan.present (preview a p P j) (2*a-p-3+i)=(Fan.present P (2*a-p-3+i) && decide (j≤i)) := by
  have := s.low;have := s.wide;have := h.all i b
  refine ⟨?_,?_,?_,?_⟩ <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [Bool.and_eq_true,Fan.present_iff,decide_eq_true_eq,
    preview,Delta.canonical,Fan.top,Fan.upper,cut,D] <;> grind only
#print axioms mainSites
end
end Current.Wide.Bay

