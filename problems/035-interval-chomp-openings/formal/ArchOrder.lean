import ArchWords
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
open Pins Crest
def precedes (a c : Nat) (l m : List Ink) : Prop :=
  ∀ x ∈ l, ∀ y ∈ m, compareAt (D a c) x y

theorem presentLink {a b : Prop} (h : b) (k : a) : a ↔ b := iff_of_true k h
theorem absentLink {a b : Prop} (h : ¬b) (k : ¬a) : a ↔ b := iff_of_false k h

macro "checkArchPair" : tactic =>
  `(tactic| (refine And.intro ?_ ?_ <;>
    (first | (apply presentLink;dsimp only;decide) | (apply absentLink;dsimp only;decide)) <;>
    simp only [Interval.D] <;> omega))

macro "checkArchBlock" : tactic =>
  `(tactic| (simp [List.pairwise_cons] <;> repeat' first | checkArchPair | apply And.intro))

theorem basePair (s : Size a c k n) : (base a).Pairwise (compareAt (D a c)) := by
  obtain ⟨_,_,_,_,_⟩:=s
  unfold base; checkArchBlock

theorem rowPair (s : Size a c k n) :
    (row a k j).Pairwise (compareAt (D a c)) := by
  obtain ⟨_,_,_,_,_⟩:=s
  unfold row;cases odd j <;> checkArchBlock

theorem tailPair (s : Size a c k n) :
    (tail a j).Pairwise (compareAt (D a c)) := by
  obtain ⟨_,_,_,_,_⟩:=s
  unfold tail;simp [List.pairwise_cons];checkArchPair

theorem rowBase (s : Size a c k n) (l : 0<j) (u : j≤n) :
    precedes a c (row a k j) (base a) := by
  obtain ⟨_,_,_,_,_⟩:=s
  unfold precedes row base;cases odd j <;> checkArchBlock

theorem tailBase (s : Size a c k n) (l : n<j) (u : j≤k) :
    precedes a c (tail a j) (base a) := by
  obtain ⟨_,_,_,_,_⟩:=s
  unfold precedes tail base;checkArchBlock

theorem tailTail (s : Size a c k n) (l : n<i) (h : i<j) (u : j≤k) :
    precedes a c (tail a j) (tail a i) := by
  obtain ⟨_,_,_,_,_⟩:=s
  unfold precedes tail;checkArchBlock

theorem tailRow (s : Size a c k n) (v : 0<i) (t : i≤n) (l : n<j) (u : j≤k) :
    precedes a c (tail a j) (row a k i) := by
  obtain ⟨_,_,_,_,_⟩:=s
  unfold precedes row tail;cases odd i <;> checkArchBlock
#print axioms tailRow
end
end Current.Wide.Arch

