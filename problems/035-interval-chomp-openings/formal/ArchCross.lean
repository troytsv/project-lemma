import ArchOrder
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
open Pins
set_option maxHeartbeats 2000000 in
theorem rowRow (s : Size a c k n) (l : 0<i) (h : i<j) (u : j≤n) :
    precedes a c (row a k j) (row a k i) := by
  obtain ⟨_,_,_,_,_⟩:=s
  unfold precedes row
  cases odd i <;> cases odd j <;> checkArchBlock

theorem inBelow {u : Ink} (e : u∈below a k j) :
    u∈base a ∨ ∃ i, 0<i ∧ i≤j ∧ u∈row a k i := by
  induction j with
  | zero => exact .inl e
  | succ j ih =>
    rw [below,List.mem_append] at e
    rcases e with r|m
    · exact .inr ⟨j+1,by omega,by omega,r⟩
    rcases ih m with r|⟨i,l,g,v⟩
    · exact .inl r
    exact .inr ⟨i,l,by omega,v⟩

theorem sorted (s : Size a c k n) (v : j≤n) :
    (below a k j).Pairwise (compareAt (D a c)) := by
  induction j with
  | zero => exact basePair s
  | succ j ih =>
    rw [below,List.pairwise_append]
    refine ⟨rowPair s,ih (by omega),?_⟩
    intro x b y h
    rcases inBelow h with r|⟨i,l,g,t⟩
    · exact rowBase s (by omega) v x b y r
    exact rowRow s l (by omega) v x b y t

theorem inExtra {u : Ink} (e : u∈extra a n j) :
    ∃ i, n<i ∧ i≤n+j ∧ u∈tail a i := by
  induction j with
  | zero => contradiction
  | succ j ih =>
    rw [extra,List.mem_append] at e
    rcases e with r|m
    · exact ⟨n+(j+1),by omega,by omega,r⟩
    obtain ⟨i,l,g,v⟩:= ih m
    exact ⟨i,l,by omega,v⟩

theorem order (s : Size a c k n) :
    (line a k n).Pairwise (compareAt (D a c)) := by
  suffices e : ∀ j, n+j≤k → (extra a n j ++ below a k n).Pairwise (compareAt (D a c)) from
    e _ (by have :=s.wide;omega)
  intro j h
  induction j with
  | zero => exact sorted s (Nat.le_refl n)
  | succ j ih =>
    have b : n<n+(j+1) := by omega
    rw [extra,List.append_assoc,List.pairwise_append]
    refine ⟨tailPair s,ih (by omega),?_⟩
    intro x v y t
    rcases List.mem_append.mp t with w|w
    · obtain ⟨i,l,g,f⟩:=inExtra w
      exact tailTail s l (by omega) h x v y f
    rcases inBelow w with r|⟨i,l,g,m⟩
    · exact tailBase s b h x v y r
    exact tailRow s l g b h x v y m
#print axioms order
end
end Current.Wide.Arch

