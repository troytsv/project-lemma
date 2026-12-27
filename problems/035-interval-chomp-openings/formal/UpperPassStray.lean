import UpperPassCapPair
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

variable {U : Board}

theorem afterStray (s : Frame a c k m) (h : stray c U r z) (l : 1≤i) (u : i<c-2) (p : U i) :
    Choice c (remove U i) := by
  obtain ⟨b,d,t,q,g,v,o,w,e⟩ := h
  have rz : r≤z := Nat.le_of_not_gt fun l => e _ l t q
  by_cases low : i<4
  · refine .inr ⟨r,by omega,t,⟨q,by omega⟩,.inl ⟨?_,?_⟩⟩
    · intro j l v p
      unfold remove
      rw [and_iff_left (show j≠i by omega),and_iff_left (show j+1≠i by omega)]
      exact g j l v p
    intro y n
    exact ⟨⟨b 1 (by omega) (by omega),fun k => n ⟨⟨b 3 (by omega) (by omega),by omega⟩,by omega⟩⟩,by omega⟩
  by_cases eq : i=r
  · subst i; exact .inl (.inl g)
  change aligned c (remove U r) at g
  obtain ⟨j,jl,jv,y,ne,adj,step⟩ := pairedStep s g (i:=i) (by omega) u ⟨p,eq⟩
  have jz : j≤z := Nat.le_of_not_gt fun l => e _ l jv y.1
  have rj := y.2
  have symm : aligned c (fun t => remove U i t ∧ t≠r ∧ t≠j) := by
    intro x a b c
    have h := step x a b c
    dsimp [remove] at h ⊢
    exact ⟨fun ⟨⟨m,n⟩,p,q⟩ => by
        obtain ⟨⟨⟨d,e⟩,f⟩,g⟩ := h.mp ⟨⟨⟨m,p⟩,n⟩,q⟩; exact ⟨⟨d,f⟩,e,g⟩,
      fun ⟨⟨m,n⟩,p,q⟩ => by
        obtain ⟨⟨⟨d,e⟩,f⟩,g⟩ := h.mpr ⟨⟨⟨m,p⟩,n⟩,q⟩; exact ⟨⟨d,f⟩,e,g⟩⟩
  by_cases iz : i=z
  · refine .inl (.inr (.inr ⟨r,j,d,by omega,jv,by omega,⟨q,by omega⟩,⟨y.1,ne⟩,?_,symm⟩))
    intro t l u q
    exact e _ (by have := q.2; omega) u q.1
  by_cases jz' : j=z
  · refine .inr ⟨r,by omega,t,⟨q,by omega⟩,.inr (.inr ⟨j,z,?_,jl,jv,⟨⟨y.1,ne⟩,rj⟩,?_,
      v,o,⟨⟨w,by omega⟩,by omega⟩,fun t l u h => e t l u h.1.1⟩)⟩
    · intro t l u; exact ⟨⟨b _ l u,by omega⟩,by omega⟩
    simpa only [remove,and_assoc] using symm
  refine .inr ⟨j,by omega,jv,⟨y.1,ne⟩,.inr (.inr ⟨r,z,?_,d,t,⟨⟨q,by omega⟩,by omega⟩,?_,
    v,o,⟨⟨w,by omega⟩,by omega⟩,fun t l u h => e t l u h.1.1⟩)⟩
  · intro t l u; exact ⟨⟨b _ l u,by omega⟩,by omega⟩
  intro t u b l
  have h := symm t u b l
  dsimp only at h ⊢
  simp only [remove,and_assoc] at h ⊢
  rw [@and_comm (t≠j) _,@and_comm (t+1≠j) _]
  exact h

theorem afterCap (s : Frame a c k m) (h : Cap c U) (l : 1≤i) (u : i<c-2) (p : U i) :
    Choice c (remove U i) := by
  rcases h with h|h|⟨r,z,h⟩
  · exact afterNeat s h u p
  · exact afterTilt s h l u p
  exact afterStray s h l u p

#print axioms afterCap

end
end UpperPass
