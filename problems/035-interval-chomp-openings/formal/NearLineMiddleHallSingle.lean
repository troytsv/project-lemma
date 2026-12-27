import NearLineMiddleHallSpare
namespace NearPass.Hall
open Interval NearRim
noncomputable section
variable {a c x y z i j r m b : Nat} {P Q : Board}

set_option maxHeartbeats 1000000


theorem singleton (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (h : b<k a c) (od : b%2=1) (u : Single a c b P) : Loss a c off P := by
  have := s.width; have := s.offset
  apply defend s ll hl _ u
  rintro Q ⟨v,p,g⟩
  refine ⟨v,?_⟩
  intro x l q
  by_cases r : x<2*a
  · have o := bOdd v l r q
    by_cases y : x≤a+b
    · left
      apply farOdd s ll hl (v.toFrame.keep l) o (fun i t => v.bound _ t.1)
      intro i t w
      have k' := ((bMove s l r w (v.bound _ t.1)).mp t).2
      have := g i t.1 w; omega
    exact splitLoss s ll hl (v.toRows.keep (by omega)) o h od
      ((bMove s l r (by omega) (v.bound _ p)).mpr ⟨p,.inl (by omega)⟩)
      (fun _ t => g _ t.1)
  obtain ⟨y,j,t,m,stop⟩ : ∃ y, 2*a≤y ∧ Q y ∧ y≠x ∧ (x=2*a+b ∨ y=2*a+b) := by
    by_cases w : x=2*a+b
    · obtain ⟨y,i,t,n⟩ := opposite v (by omega) q
      exact ⟨_,i,t,n,.inl w⟩
    exact ⟨_,by omega,p,Ne.symm w,.inr rfl⟩
  left
  have w := evenPair v (by omega) j q t m
  apply done (survives t m (by have := v.bound _ t; omega))
  apply far s ll hl w
  intro z pz h'
  have := g z pz.1.1 h'
  unfold duo cut D at pz; omega

theorem viaSingle (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : Rows a c P) (o : above a P%2=1) (h : b<k a c) (od : b%2=1)
    (p : P (2*a+b)) (g : Split a c b P) : ¬Loss a c off P := by
  rcases splitLoss s ll hl u o h od p g with w|⟨_,q,j⟩
  · exact w
  exact done q (singleton s ll hl h od j)

#print axioms singleton

end
end NearPass.Hall
