import SplitCore
namespace Gap
open Interval
noncomputable section
variable {a c x y v w t j b : Nat} {P Q : Board}

theorem bothOdd (s : Shape a c P) (m : M a c P%2=1) (n : N a c P%2=1)
    (o : ¬Odd a c P) : exitTo a c P := by
  obtain ⟨v,j⟩ := existsLast (show N a c P≠0 by omega)
  obtain ⟨y,k⟩ := existsLeast (show M a c P≠0 by omega)
  have := s.lt
  have := k.2.1
  have := j.2.1
  by_cases g : (L a c P+y+v+first a P)%2=1
  · rcases swing s k j n g with t|⟨q,z⟩
    · exact swingExit s k j g t
    have p : P (3*a) := by unfold first at q; rcases digit P (3*a) with d|d; exact d.2; have := d.1; omega
    have := td s p (by omega) (by omega)
    exact ⟨3*a,p,.inr ⟨by omega,by omega,by omega,y,v,k.survives (by unfold D; omega),
      j.survives (by unfold D; omega),by omega⟩⟩
  have e : Z a c P%2≠0 := fun q => o ⟨m,n,q,y,v,k,j,by omega⟩
  obtain ⟨x,l,h,p⟩ := popPoint (show pop P (3*a+1) (4*a-c)≠0 by unfold Z at e; omega)
  have := td s p (by omega) h
  exact ⟨x,p,.inr ⟨by omega,by omega,by omega,y,v,k.survives (by unfold D; omega),
    j.survives (by unfold D; omega),by omega⟩⟩

theorem reach (s : Shape a c P) (no : ¬test a c P) : exitTo a c P := by
  by_cases n : N a c P%2=0
  · exact nEven s n (fun h => no (.inl h))
  by_cases m : M a c P%2=0
  · by_cases p : (first a P+Z a c P)%2=0
    · exact nOddFlat s m (by omega) p
    exact nOddTall s m (by omega) p
  exact bothOdd s (by omega) (by omega) (fun h => no (.inr h))

theorem result (s : Shape a c P) : Loss a c off P ↔ test a c P := by
  induction d : count P (4*a) using Nat.strongRecOn generalizing P with
  | ind k ih =>
    have aux (x) (p : P x) : Loss a c off (cut a c P x) ↔ test a c (cut a c P x) := by
      have := (s.bound p).2
      have lt : count (cut a c P x) (4*a)<count P (4*a) :=
        size_down (fun _ t => t.1) p (fun q => q.2 (.inl rfl)) _ (by omega)
      exact ih _ (d ▸ lt) (s.keep x) rfl
    rw [recursion]
    constructor
    · rintro ⟨_,w⟩
      apply Classical.byContradiction; intro no
      obtain ⟨x,p,q⟩ := reach s no
      exact w ⟨x,p,(aux _ p).mpr q⟩
    · intro t
      refine ⟨fun h => h,?_⟩
      rintro ⟨x,p,q⟩
      exact separate s p t ((aux _ p).mp q)

end
end Gap
