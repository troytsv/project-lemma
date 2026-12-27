import SingleCap
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
structure Rook (a c r m t : Nat) (P : Board) : Prop extends Stock a c r m [a-1,r+t] P where
  big : 6≤m
  last : t+2=m ∨ t+3=m
  bottom : ∀ i, i<r → (top a P i ↔ i<m-3 ∨ i=m-2 ∧ above a r P%2=1)
  upper : ∀ i, r≤i → top a P i → r<i ∧ i<r+t
  clearEnd : above a r P%2=0 → ¬top a P (r+t-1)

theorem Rook.atB (s : Rook a c r m t P) (v : i<a) :
    T a P i ↔ i≠a-1 ∧ i≠r+t := by rw [s.list _ v]; simp

theorem Rook.lowB (s : Rook a c r m t P) (u : i≤r) : T a P i := by
  have := s.length; have := s.big; have := s.last; have := s.rd
  exact (s.atB (by omega)).mpr ⟨by omega,by omega⟩

theorem Rook.hull (s : Rook a c r m t P) (u : i<r) :
    top a (tuck a r P) i ↔ i<m-3 ∨ i=m-2 ∧ above a r P%2=1 := by
  rw [tuckTop,and_iff_left u,s.bottom i u]

theorem Rook.kept (s : Rook a c r m t P) : intactTo a (tuck a r P) m := by
  have := s.away; have := s.length
  exact fun i d => (tuckB _ (by omega)).mpr (s.lowB (by omega))

theorem Rook.bits (s : Rook a c r m t P) (u : x<m) :
    left a (tuck a r P) x=x ∧
    right a r (tuck a r P) x+1+(if x≤t then 1 else 0)=m-x := by
  have := s.length; have := s.away; have := s.big; have := s.last
  have h := s.book.right (x:=x) (by omega)
  simp only [missing,inBand,Nat.add_zero] at h
  rw [ite_eq_left (show r+x≤a-1 ∧ a-1<a by omega)] at h
  refine ⟨by rw [left,popfull (P:=T a (tuck a r P)) (fun i _ k => s.kept i (by omega)),Nat.sub_zero],?_⟩
  split at h <;> split <;> omega

theorem Rook.prefix (s : Rook a c r m t P) (u : x≤m-3) :
    pop (top a (tuck a r P)) 0 x=x := by
  have := s.away
  rw [popfull (P:=top a (tuck a r P)) (fun i _ k =>
    (s.hull (by omega)).mpr (.inl (by omega))),Nat.sub_zero]

theorem Rook.moveA (σ : Pass a c) (s : Rook a c r m t P) (v : x<a) : failed a c σ.J P x := by
  have := s.away; have := s.big; have := s.length; have := s.em; have := s.last
  by_cases h : x≤r
  · unfold failed
    rw [s.early h]
    apply s.base.opposition σ h (s.kept 0 (by omega))
    intro e
    have f := (pair.ext s.toParams h e).2
    obtain ⟨l,g⟩ := s.bits f
    obtain ⟨q,w⟩ := e
    have : x≤m-3 := by split at g <;> omega
    rw [s.base.prefixC f,s.prefix this]; omega
  exact s.late σ (by omega) v (j:=m) (by omega) (by omega)
    (by rw [left,popfull (P:=T a (tuck a r P)) (fun _ _ k => s.kept _ k),Nat.sub_zero]; omega)

theorem Rook.home (σ : Pass a c) (s : Rook a c r m t P) (v : i<m-3) :
    failed a c σ.J P (2*a+i) := by
  have := s.away; have := s.big; have := s.length; have := s.em; have := s.last
  have u : m-3<m := by omega
  have h := s.base.cutTop u i
  have p := h.mpr ⟨(s.hull (by omega)).mpr (.inl v),v⟩
  obtain ⟨l,g⟩ := s.bits u
  rw [ite_eq_left (show m-3≤t by omega)] at g
  have d : pair a r (tuck a r P) (m-3) := by unfold pair; omega
  apply reply (y:=m-3) ⟨s.floor _ (by omega),by unfold D; omega⟩
  rw [s.fall (by omega),swap]
  refine s.base.cPair σ u d (s.kept 0 (by omega)) ?_ p (.inr (.inl ?_))
  · rw [s.base.prefixC u,s.prefix (Nat.le_refl _)]; omega
  intro q
  have := (s.atB (i:=a-1) (by omega)).mp q.1; omega
end
end Layers
