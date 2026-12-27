import MiddlePass
import UpperPass
import ArchSpanFinal
import EdgePass

namespace CheckGrowing
open JournalSix Interval
variable {a c : Nat}

theorem stages (s : Rim.Size a c) : Rim.Stages a c :=
  ⟨Current.Wide.Arch.Span.proved s, MiddlePass.proved s, UpperPass.proved s⟩

theorem law (s : Rim.Size a c) (x : Nat) : opening a c x ↔ forecast a c x :=
  Rim.complete s (stages s) (EdgePass.proved s) x

theorem wins (s : Rim.Size a c) : Wins a c .A (S a c) :=
  Rim.winning s (stages s)

theorem raw : ∀ a c : Nat, 10≤c → 3*c+1≤a → a%2=1 → c%2=0 →
    ∀ x,
       ((0<x ∧ (∃ L : List Nat, L.sum=x ∧ ∀ g∈L, a≤g ∧ g≤2*a-c) ∧
       Physical.Lost a c (fun y=> (0<y ∧ Physical.Sum a c y) ∧ (y<x ∨
         ¬∃ M : List Nat, M.sum=y-x ∧ ∀ d∈M, a≤d ∧ d≤2*a-c))) ↔
       ∃ j, j+1<c/2 ∧ x=15*a-2*c-2+2*j) := by
  intro a c lo w oa ec x
  rw [←and_assoc]
  apply Iff.trans (Physical.equiv (by omega : c<a)).symm
  rw [law ⟨lo,w,ec,oa⟩,forecast]
  constructor
  · intro h
    exact ⟨(x+2*c+2-15*a)/2,by omega,by omega⟩
  rintro ⟨j,h,rfl⟩
  omega

def moves (a c : Nat) := List.range' (15*a-2*c-2) (c/2-1) 2

theorem enumerate (s : Rim.Size a c) :
    (moves a c).length=c/2-1 ∧ (moves a c).Nodup ∧
    (∀ x, Physical.start a c x ↔ x ∈ moves a c) := by
  refine ⟨List.length_range', List.nodup_range' 2, ?_⟩
  intro x
  rw [moves,List.mem_range']
  have h:=raw a c s.offset s.width s.odd s.even x
  rw [←and_assoc] at h
  apply h.trans
  exact ⟨fun ⟨j,r,q⟩=>⟨j,by omega,q⟩,fun ⟨j,r,q⟩=>⟨j,by omega,q⟩⟩

theorem first (x : Nat) : Physical.start 31 10 x ↔ x ∈ [443,445,447,449] :=
  (enumerate (a:=31) (c:=10) ⟨by decide,by decide,rfl,rfl⟩).2.2 x

theorem nextCase (x : Nat) : Physical.start 37 12 x ↔ x ∈ [529,531,533,535,537] :=
  (enumerate (a:=37) (c:=12) ⟨by decide,by decide,rfl,rfl⟩).2.2 x

#print axioms stages
#print axioms law
#print axioms wins
#print axioms raw
#print axioms enumerate
#print axioms first
#print axioms nextCase
end CheckGrowing
