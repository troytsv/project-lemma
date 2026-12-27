import ArchRelayLow
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Relay
open Profile CapeRead
set_option maxHeartbeats 750000
theorem acceptsAll (s : Size a c k n) (o : n%2=1) : Portable a c k n := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big;have :=s.odd
  obtain ⟨r,l⟩:∃ r,n+(0+2*r)=k := ⟨(k-n)/2,by omega⟩
  obtain ⟨m,u⟩:∃ m,3+2*m+4=n := ⟨(n-7)/2,by omega⟩
  intro P h b t
  exact (lowerBoard s (CapeWord.certify l u) h b).mp (calculate.mpr (t _ _ l u))

theorem support (s : Size a c k n) (o : n%2=1) : Support a c k n := by
  have :=s.offset;have :=s.sum
  intro Q h
  exact acceptsAll s o h.toReady (fun y p=>by have :=h.bound _ p;omega) (fun _ _=>sillChain s h)

theorem complete (s : Size a c k n) (o : n%2=1) (h : Room a c b P)
    (u : 4*a≤b) (r : x<3*a) :
    goodAt a c off P x ↔
      ∃ j, x=2*a+j ∧ n<j ∧ j≤k+1 ∧ j%2=0 ∧
        pop P (4*a+(j-n)) (4*a+j)%2=0 ∧ (k=n → ¬P (4*a+1)) := by
  have :=s.offset;have :=s.big;have :=s.sum
  have t (j) := allCandidates s o (foundation s o) (support s o) (acceptsAll s o) h u (j:=j)
  constructor
  · intro p
    have l : 2*a≤x :=Nat.le_of_not_gt (fun e=>h.clear s (by omega) ⟨x,e,p⟩)
    have d : Eligible k n (x-2*a) := by
      apply Classical.byContradiction;intro z
      obtain ⟨_,_,_,v⟩:=elsewhere s o h u l r z
      exact v.reject p
    have j:=t _ d
    rw [show 2*a+(x-2*a)=x by omega] at j
    exact ⟨x-2*a,by omega,d.1,d.2.1,d.2.2,j.mp p⟩
  rintro ⟨j,rfl,l,w,e,v⟩
  exact (t (j:=j) ⟨l,w,e⟩).mpr v

theorem sharp (s : Size a c k n) (o : n%2=1) (b : Nat) :
    (∀ P, Front a c (Physical.Board a c) b P → ∀ x, x<3*a → ¬goodAt a c off P x) ↔
      (if k=n then 4*a+2 else 4*a+k+1)≤b := by
  have :=s.offset;have :=s.sum;have :=s.big;have :=s.wide
  split
  · next e =>
    subst k
    constructor
    · intro v;exact Nat.le_of_not_gt fun g=>v _ (frontTrunc s (by omega : b≤4*a+1)) _
        (by omega : 2*a+(n+1)<3*a) (shortOpening s (acceptsAll s o) (foundation s o))
    intro t P p x l q
    have h:=frontRoom s.region (by omega) p
    obtain ⟨_,_,_,_,_,_,z⟩:=(complete s o h (by omega) l).mp q
    exact z rfl (h.haveAt _ (by omega) (by omega))
  exact threshold s o (by omega) b
#print axioms complete
#print axioms sharp
end Relay
end
end Current.Wide.Arch

