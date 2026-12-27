import Layout

namespace Rim
open Interval
noncomputable section

variable {a c t x y z i j : Nat} {P : Board}

theorem linked (s : Start a c t) (h : pair a c t x y) : y=x+1 ∧ ¬pin a x ∧ ¬pin a y := by
  obtain ⟨⟨_,_,_,_⟩,_,_,_⟩ := s
  unfold pair Adj at h; unfold pin
  omega

theorem away (s : Start a c t) (h : pair a c t x y) (p : fixed a c z) :
    ¬Gone a c x y z := by
  obtain ⟨⟨_,_,_,_⟩,_,_,_⟩ := s
  unfold pair Adj at h; unfold fixed at p
  unfold Gone D
  omega

theorem neighboring (s : Size a c) (h : y=x+1) (z : Nat) :
    Gone a c x y z ↔ (x≤z ∧ z≤x+1) ∨ (x+a≤z ∧ z+c≤x+1+2*a) ∨ x+2*a≤z := by
  obtain ⟨_,_,_,_⟩ := s
  unfold Gone D
  omega

set_option maxHeartbeats 1000000 in
theorem pairedDeletion (s : Start a c t) (h : pair a c t x y) (k : align a c t i j) :
    Gone a c x y i ↔ Gone a c x y j := by
  have v := (linked s h).1
  rw [neighboring s.toSize v,neighboring s.toSize v]
  obtain ⟨⟨_,_,_,_⟩,_,_,_⟩ := s
  unfold align pair Adj at k
  unfold pair Adj at h
  rcases h with h|h|h|h <;> rcases k with (k|k|k|k)|k <;> omega

theorem stepPair (s : Start a c t) (u : Path a c t P) (h : pair a c t x y) :
    Path a c t (duo a c P x y) := by
  obtain ⟨_,p,q⟩ := linked s h
  refine ⟨(u.toFloor.after s.toSize p).after s.toSize q,
    fun i b => u.sub _ b.1.1,fun i hi => (duo_eq ..).mpr ⟨u.hold i hi,away s h hi⟩,?_⟩
  intro i j k
  rw [duo_eq,duo_eq,u.kept _ _ k,pairedDeletion s h k]

theorem mainPair (s : Start a c t) (u : Path a c t P) (p : P x)
    (e : On (pair a c t) x) :
    Return a c (Path a c t) (cut a c P x) := by
  obtain ⟨i,j,h,rfl|rfl⟩ := e
  · have f := (linked s h).1
    have := s.offset; have := s.width
    exact reply ((u.kept _ _ (.inl h)).mp p) (by unfold D; omega) (stepPair s u h)
  have f := (linked s h).1
  have := s.offset; have := s.width
  apply reply ((u.kept _ _ (.inl h)).mpr p) (by unfold D; omega)
  rw [swapped]; exact stepPair s u h

theorem mainCover (s : Start a c t) (u : Path a c t P) (p : P x) :
    fixed a c x ∨ zed a c x ∨ On (pair a c t) x := by
  have hx := u.zone s p
  obtain ⟨⟨_,_,_,_⟩,_,_,_⟩ := s
  by_cases h : fixed a c x
  · left; exact h
  right
  by_cases v : zed a c x
  · left; exact v
  right
  unfold fixed at h; unfold zed at v
  have e : (3≤x ∧ x<t) ∨ (t+1≤x ∧ x<c) ∨
      (2*a+1+t-c≤x ∧ x<2*a) ∨ (2*a+1≤x ∧ x<2*a+t) := by omega
  rcases e with e|e|e|e
  · exact extend (fun _ _ q => .inl q) (block e (by omega))
  · exact extend (fun _ _ q => .inr (.inl q)) (block e (by omega))
  · exact extend (fun _ _ q => .inr (.inr (.inl q))) (block e (by omega))
  exact extend (fun _ _ q => .inr (.inr (.inr q))) (block e (by omega))

end
end Rim
