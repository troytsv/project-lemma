import FanPassFourA
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
theorem four (s : Size a c) (g : Legal a c P) (t : P (a-1)) (r : full a c P)
    (n : ¬P a) (b : ∀ z, P z → z<2*a-1) (e : pop P a (2*a-1)%2=0)
    (h : ∀ i, 1≤i → i<c-2 → i%2=1 → (P (a+i) ↔ P (a+i+1)))
    (k : highPairs c (fun i => P (2*a+1-c+i))) : Lose a c P := by
  have := s.width;have := s.offset;have := s.odd;have := s.even
  obtain ⟨j,v⟩ := rail.get s k
  have m : Frame a c j P := by
    refine ⟨t,r,n,b,e,?_,v⟩
    rintro i _ ⟨l,rfl,b,p⟩
    have u := h (i-a) (by omega) (by omega) (by omega)
    rwa [Nat.add_sub_of_le (by omega)] at u
  apply rule (I:=Frame a c j) g (by intro z p;have := b _ p;omega) m
  intro Q u q ih
  refine ⟨fun f => f.2.elim (fun n => n (q.row _ (by omega)))
    (fun d => d.1.mp (q.row _ (by omega)) (q.row _ (by omega))),?_⟩
  intro x p
  have l := u.1 _ p; unfold second hole at l
  by_cases gr : x<a-c
  · exact q.attack s u gr
  by_cases et : x=a-1
  · subst x
    have y := survives (a:=a) (c:=c) (x:=a-1) (q.row (c-1) (by omega)) (by omega) (by omega)
    refine Play.pick y (flat s (pair u _ _) (fun f => gone _ _ _ _ f.1)
      (i:=c-1) (by omega) ?_ ?_ ?_)
    · intro z h; have := q.bound _ h.1.1;have := h.2;unfold D at this;omega
    · have d := grDrop (a:=a) (c:=c) y (by omega)
      rw [grSame (x:=a-1) (by omega)] at d
      have p : ground a c Q=a-c := by
        unfold ground;rw [popfull (fun _ _ v => q.row _ v)];omega
      omega
    unfold low
    rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]
    exact (q.pop s).1
  have nx : x≠a := fun e => q.na (e ▸ p)
  obtain ⟨y,k,h⟩ := q.next s p (by omega)
  exact Play.pick k (ih x p y k h)

#print axioms four
end
end Rim.Fans
