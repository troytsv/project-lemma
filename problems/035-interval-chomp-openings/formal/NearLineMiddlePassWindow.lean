import NearLineMiddlePassInitial
namespace NearPass.Band
open Interval NearRim
noncomputable section
variable {a c x y i j l r z : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


def inBand (a j : Nat) (P : Board) := ∀ i, i<a → (P (a+i) ↔ i≠j)

theorem Zone.single (s : Size a c) (f : Zone a c P) (l : c-2≤j) (_u : j≤a-3) :
    inBand a j (cut a c P (a+j)) := by
  have := s.width;have := s.offset
  intro i t
  rw [cut,and_iff_right (f.C _ (by omega) (by omega))]
  unfold D;omega

theorem Zone.slice (s : Size a c) (f : Zone a c P) (l : c-1≤j) (u : j≤a-3)
    (h : 2*a≤z) :
    cut a c P (a+j) z ↔ z<2*a+j ∨
      (3*a+(j-(c-1))≤z ∧ z<3*a+j ∧ (z≠3*a ∨ P (3*a))) := by
  have := s.width;have := s.offset
  constructor
  · rintro ⟨p,k⟩
    unfold D at k
    by_cases v : z<2*a+j
    · exact .inl v
    exact .inr ⟨by omega,by omega, by by_cases m : z=3*a; exact .inr (m ▸ p); exact .inl m⟩
  rintro (k|⟨t,r,w⟩)
  · exact ⟨f.C _ (by omega) (by omega),by unfold D;omega⟩
  refine ⟨?_,by unfold D;omega⟩
  by_cases t' : z=3*a
  · subst z;exact w.resolve_left (fun t=>t rfl)
  exact f.fourth _ (by omega) (by omega)

theorem Zone.interval (s : Size a c) (f : Zone a c P) (l : c≤j) (u : j≤a-3)
    (h : 2*a≤z) :
    cut a c P (a+j) z ↔ z<2*a+j ∨ (3*a+(j-(c-1))≤z ∧ z<3*a+j) := by
  have := s.offset
  rw [f.slice s (by omega) u h]
  omega

theorem Zone.T (s : Size a c) (f : Zone a c P) (l : c≤j) (u : j≤a-3) :
    NearPass.T a (cut a c P (a+j)) a=j := by
  have := s.width;have := s.offset
  have k : ∀ z, 2*a≤z → z<2*a+a → (cut a c P (a+j) z ↔ z<2*a+j) := by
    intro z v t;rw [f.interval s l u v];omega
  unfold NearPass.T
  rw [Gap.add _ (j:=2*a+j) (by omega) (by omega),
    popfull (l:=2*a) (r:=2*a+j) (fun z i t=>(k z i (by omega)).mpr t),
    pop0 (l:=2*a+j) (fun z i t p=>by have := (k _ (by omega) t).mp p;omega)]
  omega

theorem Zone.Dsize (s : Size a c) (f : Zone a c P) (l : c≤j) (u : j≤a-3) :
    pop (cut a c P (a+j)) (3*a) (3*a+j)=c-1 := by
  have := s.width;have := s.offset
  rw [Gap.add _ (j:=3*a+(j-(c-1))) (by omega) (by omega),
    pop0 (l:=3*a) (by intro z d t p;have := (f.interval s l u (by omega)).mp p;omega),
    popfull (l:=3*a+(j-(c-1))) (fun z i t=>(f.interval s l u (by omega)).mpr (.inr ⟨i,t⟩))]
  omega

theorem Zone.noMiddle (s : Size a c) (pt : ProtectedTarget a c) (f : Zone a c P)
    (l : (c-2)+(c-1)≤j) (u : j≤a-3) : ¬goodAt a c off P (a+j) := by
  have := s.width;have := s.offset;have := s.even
  rintro ⟨_,t⟩
  have q := (pt (f.toFrame.keep (Nat.le_add_right _ _)) l u (f.single s (by omega) u)
    (fun i k=>(f.interval s (by omega) u (by omega)).mpr (.inl (by omega)))
    (fun z p=>by
      by_cases v : 2*a≤z
      · exact (f.interval s (by omega) u v).mp p
      exact .inl (by omega))).mp t
  have := f.Dsize s (by omega) u
  omega

end
end NearPass.Band
