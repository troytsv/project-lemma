import SplitValue
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

/- All lower points through the last upper index are present. Extra isolates
   need not form a contiguous interval. -/
structure Full (a c r : Nat) (P : Board) : Prop extends Field a c r P where
  er : r%2=0
  space : r<a
  core : ∀ j, j≤r → P j
  below : ∀ j, j<a → T a P j → ∀ t, t≤j → P t

def alarm (a r : Nat) (P : Board) :=
  ∃ x b, x≤r ∧ pair a r P x ∧ first a r P b ∧ b%2=0
def except (a r : Nat) (P : Board) :=
  low a r P=1 ∧ high a r P=1 ∧
  ∃ b, first a r P b ∧ b%2=0 ∧ r+b<a ∧ T a P (r+b)
def ok (a r : Nat) (P : Board) :=
  low a r P%2=high a r P%2 ∧ ¬alarm a r P ∧ ¬except a r P

theorem Full.shrink (s : Full a c r P) (x) : Full a c r (cut a c P (a+x)) := by
  refine ⟨s.toField.stay _,s.er,s.space,?_,?_⟩
  · intro i u; exact ⟨s.core i u,by have := s.space; unfold D; omega⟩
  · intro j h t i d; exact ⟨s.below _ h t.1 i d,by unfold D; omega⟩

theorem chop (s : Range a c r) (d : r<x) (h : x<a) (u : j<a) :
    T a (cut a c P x) j ↔ T a P j ∧ j<x := by
  have := s.short
  unfold T cut; rw [s.compare h u]; exact and_congr_right fun _ => by omega

theorem Full.chopAt (s : Full a c r P) (d : r<x) (h : x<a) :
    Full a c r (cut a c P x) := by
  refine ⟨s.toField.stay _,s.er,s.space,?_,?_⟩
  · intro i u; exact ⟨s.core i u,by unfold D; omega⟩
  · intro j k t i l
    have := (chop s.toRange d h k).mp t
    exact ⟨s.below _ k t.1 i l,by unfold D; omega⟩

def sameL (a r : Nat) (P Q : Board) := ∀ i, i<r → (T a Q i ↔ T a P i)
def sameR (a r : Nat) (P Q : Board) := ∀ i, r≤i → i<a → (T a Q i ↔ T a P i)

theorem chopL (s : Range a c r) (d : r<x) (h : x<a) :
    sameL a r P (cut a c P x) := by
  intro i k; rw [chop s d h (by omega)]; exact and_iff_left (by omega)

theorem sameL.combine {R} (g : sameL a r P Q) (f : sameL a r Q R) : sameL a r P R :=
  fun i k => (f i k).trans (g i k)
theorem sameL.counts (g : sameL a r P Q) : low a r Q=low a r P :=
  popEq (fun i _ u => g i u)
theorem sameL.prefix (g : sameL a r P Q) (u : x≤r) : left a Q x=left a P x :=
  popEq (fun i _ h => g i (by omega))
theorem sameL.head (g : sameL a r P Q) (v : first a r Q b) : first a r P b :=
  ⟨v.1,(g _ v.1).mp v.2.1,fun j w p => v.2.2 _ w ((g j (by have := v.1; omega)).mpr p)⟩
theorem sameR.suffix (g : sameR a r P Q) (x) : right a r Q x=right a r P x :=
  popEq (fun i l h => g i (by omega) h)

theorem leftStart (p : first a r P b) : left a P (b+1)=1 := by
  refine popSingle (by omega) (by omega) p.2.1 ?_
  intro z _ i t; have := p.le t; omega

theorem rightStart (_o : r≤j) (u : j<a) (_p : T a P j)
    (v : ∀ t, r≤t → t<j → ¬T a P t) (x : Nat) (k : r+x≤j) :
    right a r P x=high a r P := by
  unfold right high
  rw [Gap.add (T a P) (j:=r+x) (l:=r) (r:=a) (by omega) (by omega),
    pop0 (l:=r) (r:=r+x) (by intro t l h; exact v t l (by omega)),Nat.zero_add]

theorem uniqueAt {l u : Nat} (j1 : l≤j) (j2 : j<u) (p : P j)
    (s : pop P l u=1) (i1 : l≤i) (i2 : i<u) (h : P i) : i=j := by
  by_cases e : i=j
  · exact e
  have d := popDrop (Q:=fun t => P t ∧ t≠j) j1 j2 p (by intro _ _ _; rfl)
  have z := contains (P:=fun t => P t ∧ t≠j) i1 i2 ⟨h,e⟩
  omega

theorem lastOne (h : j<a) (l : r≤j) (p : T a P j)
    (w : ∀ i, j<i → i<a → ¬T a P i) :
    right a r P (j-r)=1 := by
  refine popSingle (by omega) h p ?_
  intro i t e q; have : i≤j := Nat.le_of_not_gt fun v => w _ v e q
  omega

theorem oneLeft (l : low a r P=1) (g : first a r P b) (u : x≤r) (k : b<x) :
    left a P x=1 := by
  refine popSingle (by omega) k g.2.1 ?_
  intro i p q h
  exact uniqueAt (by omega) g.1 g.2.1 l p (by omega) h

theorem alert (s : Full a c r P) (e : bot a P%2=0)
    (h : alarm a r P) : ¬Loss a c off P := by
  obtain ⟨x,b,l,p,j,d⟩ := h
  have := s.er
  have := s.space
  exact fun w => (recursion.mp w).2 ⟨x,s.core _ l,
    (testA s.toField l (by omega) (s.core _ l)).mpr (.inr ⟨p,b,j,by omega⟩)⟩

theorem exception (s : Full a c r P) (e : bot a P%2=0)
    (h : except a r P) : ¬Loss a c off P := by
  obtain ⟨l,k,b,f,q,u,j⟩ := h
  have w : Split a c r P := by
    refine ⟨s.toField,?_⟩
    intro i d t z m n v
    have := uniqueAt (by omega) f.1 f.2.1 l (by omega) d t
    have := uniqueAt (by omega) u j k m n v
    omega
  rw [loss w]
  have := s.er
  rintro (v|⟨_,_,y,i,p⟩)
  · unfold even at v; omega
  have := i.le f.2.1
  have := f.le i.2.1
  omega
end
end Layers
