import EdgeFifthLand
namespace Current.Wide.Arch.EdgeFifth
open Interval Watch Profile CrestRead CrestPass
noncomputable section
variable {a c k n i j r m x y t : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

theorem synced (s : Size a c k n) (e : n%2=0) (w : n+3≤k)
    (lo : 2≤i) (hi : i<k+n) (d : i≤n ∨ k<i) (l : n<j) (u : j≤k)
    (guard : ∀ P, Room a c (3*a) P →
      (∀ z, z<a → (P (3*a+z) ↔ z≠i ∧ z≠j ∧ (z≠k+n ∨ P (3*a+(k+n))))) →
      ∀ x, x≤3*a → ¬goodAt a c off P x)
    (f : Room a c (3*a) P)
    (q : ∀ z, z<a → (P (3*a+z) ↔ z≠i ∧ z≠j ∧ (z≠k+n ∨ P (3*a+(k+n)))))
    (b : ∀ z, P z → z≤4*a+k+1) (a0 : P (4*a) ↔ P (3*a+(k+n)))
    (p : pop P (4*a+1) (4*a+k+2)%2=0) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.big
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind v ih =>
    have recur {x y} (px : P x) (py : P y) (lx : 3*a+(k+n)≤x) (ly : 3*a+(k+n)≤y)
        (d : ¬D a c x y) (same : duo a c P x y (4*a) ↔ duo a c P x y (3*a+(k+n)))
        (even : pop (duo a c P x y) (4*a+1) (4*a+k+2)%2=0) : Answer a c P x y := by
      have := b x px
      have dec := size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) px
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      refine ⟨px,⟨py,d⟩,ih _ (t ▸ dec) (kept s f (by omega) (by omega)) ?_
        (fun z g=>b z g.1.1) same even rfl⟩
      intro z h
      by_cases g : z=k+n
      · subst z;exact ⟨fun h=>⟨by omega,by omega,.inr h⟩,fun v=>v.2.2.resolve_left (by simp)⟩
      unfold duo cut
      rw [q z h]
      unfold D;omega
    have top (r : P (4*a)) : Answer a c P (4*a) (3*a+(k+n)) := by
      refine recur r (a0.mp r) (by omega) (by omega) (by unfold D;omega)
        (iff_of_false (fun v=>v.1.2 (.inl rfl)) (fun v=>v.2 (.inl rfl))) ?_
      rw [popEq (Q:=P)];exact p
      exact fun z h g=>⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,px,r⟩
    have bx := b x px
    by_cases t₀ : x≤3*a
    · exact guard P f q x t₀ ⟨px,r⟩
    by_cases a₁ : x=4*a
    · subst x;exact (top px).reject ⟨px,r⟩
    by_cases a₂ : x=3*a+(k+n)
    · subst x;exact ((top (a0.mpr px)).flip (by unfold D;omega)).reject ⟨px,r⟩
    by_cases a₃ : 4*a+1≤x
    · obtain ⟨y,h,g,py,ne⟩ := popOther a₃ (by omega) px p
      have aa : ¬D a c x y := by unfold D;omega
      refine (recur px py (by omega) (by omega) aa ?_ ?_).reject ⟨px,r⟩
      · exact ⟨fun v=>⟨⟨a0.mp v.1.1,by unfold D;omega⟩,by unfold D;omega⟩,
          fun v=>⟨⟨a0.mpr v.1.1,by unfold D;omega⟩,by unfold D;omega⟩⟩
      have erase (Q : Pos) (x) (l : 4*a+1≤x) (u : x<4*a+k+2) (h : Q x) :=
        popDrop (Q:=cut a c Q x) l u h (by
          intro z j r; exact ⟨fun p=>⟨p.1,by have :=p.2;unfold D at this;omega⟩, fun p=>⟨p.1,by unfold D;omega⟩⟩)
      have := erase P x a₃ (by omega) px
      have := erase (cut a c P x) y h g ⟨py,aa⟩
      unfold duo;omega
    obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    by_cases small : z=1
    · subst z
      obtain ⟨y,h,g,ne⟩ : ∃ y, 2≤y ∧ y≤3 ∧ y≠i :=
        if t : i=2 then ⟨3,by omega⟩ else ⟨2,by omega⟩
      have v:=respond s e w lo hi d l u f q b a0 h (by omega)
        ((q y (by omega)).mpr (by omega))
      exact (v.flip (by unfold D;omega)).reject ⟨px,r⟩
    exact (respond s e w lo hi d l u f q b a0 (by omega) (by omega) px).reject ⟨px,r⟩
#print axioms synced
end
end Current.Wide.Arch.EdgeFifth
