import UpperPassCap
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

variable {U : Board}

def remove (U : Board) (i : Nat) : Board := fun j => U j ∧ j≠i

def Choice (c : Nat) (U : Board) :=
  highPairs c U ∨ ∃ v, 1≤v ∧ v<c-2 ∧ U v ∧ Cap c (remove U v)

theorem startCap (s : Frame a c k m) (h : High a c P) (l : 1≤i) (r : i<c-2) :
    Cap c (remove (H a c P) i) := by
  have := s.arith
  by_cases d : i≤3
  · left
    constructor
    · intro t u v o
      unfold remove
      rw [and_iff_right (h t (by omega) v),and_iff_right (h _ (by omega) (by omega))]
      omega
    intro p q
    exact ⟨h 1 (by omega) (by omega),fun e => q ⟨h 3 (by omega) (by omega),by omega⟩⟩
  by_cases e : i=c-3
  · refine .inr (.inl ⟨?_,fun p => p.2 e.symm⟩)
    intro t u v o
    unfold remove
    rw [and_iff_right (h t (by omega) (by omega)),and_iff_right (h _ (by omega) (by omega))]
    omega
  let j := if i%2=0 then i+1 else i-1
  have g : 4≤j ∧ j<c-2 ∧ j≠i := by unfold j; split <;> omega
  refine .inr (.inr ⟨j,c-3,fun t u v => ⟨h t u (by omega),by omega⟩,g.1,g.2.1,
    ⟨h j (by omega) g.2.1,g.2.2⟩,?_,by omega,by omega,⟨h _ (by omega) (by omega),by omega⟩,by omega⟩)
  intro t u v o
  dsimp only [remove]
  rw [and_iff_right (h t (by omega) v),and_iff_right (h _ (by omega) (by omega))]
  unfold j
  split <;> omega

theorem capChoice (h : Cap c U) : Choice c U := by
  rcases h with h|h|⟨r,z,b,l,v,p,g,_⟩
  · exact .inl (.inl h.1)
  · exact .inl (.inr (.inl h))
  exact .inr ⟨r,by omega,v,p,.inl ⟨g,fun _ _ => ⟨b _ (by omega) (by omega),by omega⟩⟩⟩

theorem pairedStep (s : Frame a c k m) (h : aligned c U) (l : 4≤i) (r : i<c-2) (q : U i) :
    ∃ v, 4≤v ∧ v<c-2 ∧ U v ∧ v≠i ∧
      (i=v+1 ∧ v%2=0 ∨ v=i+1 ∧ i%2=0) ∧ aligned c (remove (remove U i) v) := by
  have := s.arith
  let v := if i%2=0 then i+1 else i-1
  have g : 4≤v ∧ v<c-2 ∧ v≠i ∧ (i=v+1 ∧ v%2=0 ∨ v=i+1 ∧ i%2=0) := by
    unfold v; split <;> omega
  refine ⟨v,g.1,g.2.1,?_,g.2.2.1,g.2.2.2,?_⟩
  · rcases g.2.2.2 with ⟨b,w⟩|⟨b,w⟩
    · exact (h _ g.1 g.2.1 w).mpr (b ▸ q)
    exact b ▸ (h _ l r w).mp q
  intro j u w o
  unfold remove
  rw [h j u w o]
  simp only [and_assoc]
  apply and_congr_right
  intro _
  omega

theorem afterNeat (s : Frame a c k m) (h : neat c U) (r : i<c-2) (q : U i) :
    Choice c (remove U i) := by
  by_cases l : 4≤i
  · obtain ⟨v,d,u,p,n,_,g⟩ := pairedStep s h.1 l r q
    refine .inr ⟨v,by omega,u,⟨p,n⟩,.inl ⟨g,?_⟩⟩
    intro z b
    exact ⟨⟨h.2 z.1.1 (fun a => b ⟨⟨a,by omega⟩,by omega⟩),by omega⟩,by omega⟩
  refine .inl (.inl ?_)
  intro j d u o
  unfold remove
  rw [and_iff_left (show j≠i by omega),and_iff_left (show j+1≠i by omega),h.1 j d u o]

theorem afterTilt (s : Frame a c k m) (h : tilted c U) (l : 1≤i) (r : i<c-2) (q : U i) :
    Choice c (remove U i) := by
  have := s.arith
  have ne : i≠c-3 := fun e => h.2 (e ▸ q)
  let v := if i%2=1 then i+1 else i-1
  have g : 1≤v ∧ v<c-3 ∧ v≠i ∧ (i=v+1 ∧ v%2=1 ∨ v=i+1 ∧ i%2=1) := by
    unfold v; split <;> omega
  refine .inr ⟨v,g.1,by omega,⟨?_,g.2.2.1⟩,.inr (.inl ⟨?_,fun t => h.2 t.1.1⟩)⟩
  · rcases g.2.2.2 with ⟨b,w⟩|⟨b,w⟩
    · exact (h.1 _ g.1 g.2.1 w).mpr (b ▸ q)
    exact b ▸ (h.1 _ l (by omega) w).mp q
  intro j u w o
  unfold remove
  rw [h.1 j u w o]
  simp only [and_assoc]
  apply and_congr_right; intro _; omega

end
end UpperPass
