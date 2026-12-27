import StrandBridge
import NearLineLaw

namespace CheckStrand
open Interval Interval.Strand

theorem raw : ∀ a c : Nat, 10≤c → c%2=0 → a+1=3*c →
    ∀ x,
       ((0<x ∧ (∃ L : List Nat, L.sum=x ∧ ∀ g∈L, a≤g ∧ g≤2*a-c) ∧
       Physical.Lost a c (fun y=> (0<y ∧ Physical.Sum a c y) ∧ (y<x ∨
         ¬∃ M : List Nat, M.sum=y-x ∧ ∀ d∈M, a≤d ∧ d≤2*a-c))) ↔
       ∃ j, j+2<c/2 ∧ x=12*a-c+2*j) := by
  intro a c lo ec w x
  rw [←and_assoc]
  exact (Physical.equiv (by omega : c<a)).symm.trans
    (bridge ⟨lo,ec,w⟩ (lower ⟨lo,ec,w⟩) x)

def moves (a c : Nat) := List.range' (12*a-c) (c/2-2) 2

theorem enumerate {a c : Nat} (s : Size a c) :
    (moves a c).length=c/2-2 ∧ (moves a c).Nodup ∧
    (∀ x, Physical.start a c x ↔ x ∈ moves a c) := by
  refine ⟨List.length_range', List.nodup_range' 2, ?_⟩
  intro x
  rw [moves,List.mem_range']
  have h:=raw a c s.bound s.even s.line x
  rw [←and_assoc] at h
  apply h.trans
  exact ⟨fun ⟨j,r,q⟩=>⟨j,by omega,q⟩,fun ⟨j,r,q⟩=>⟨j,by omega,q⟩⟩

theorem first (x : Nat) : Physical.start 29 10 x ↔ x ∈ [338,340,342] :=
  (enumerate (a:=29) (c:=10) ⟨by decide,rfl,rfl⟩).2.2 x

theorem nextCase (x : Nat) : Physical.start 35 12 x ↔ x ∈ [408,410,412,414] :=
  (enumerate (a:=35) (c:=12) ⟨by decide,rfl,rfl⟩).2.2 x

theorem endpoints {a c : Nat} (s : Size a c) :
    (Physical.start a c (12*a-c) ∧ Physical.start a c (12*a-6)) ∧
    (¬Physical.start a c (15*a-2*c-2) ∧ ¬Physical.start a c (15*a-c-6)) :=
  edges s (lower s)

#print axioms raw
#print axioms enumerate
#print axioms first
#print axioms nextCase
#print axioms endpoints
end CheckStrand

