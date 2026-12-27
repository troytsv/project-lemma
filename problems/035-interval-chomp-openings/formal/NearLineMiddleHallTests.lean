import NearLineMiddleHallSpec
namespace NearPass.Hall
open Interval NearRim
noncomputable section
variable {a c x y z i j r m b : Nat} {P Q : Board}

set_option maxHeartbeats 1000000


def AFree (a c : Nat) (P : Board) := ∀ x, x<a → ¬goodAt a c off P x

theorem classify (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Frame a c P) (lo : ∀ x, x<c-1 → ¬LowTest a c P x)
    (hi : ∀ y, y<c-1 → ¬HighTest a c P y) : AFree a c P := by
  have := s.width; have := s.offset
  intro i l w
  by_cases m : i<c-1
  · exact lo i m ((ll _ f i m).mp w)
  by_cases v : i<d a c
  · exact middleA s f (by omega) v w
  have h := f.field.1 _ w.1; unfold first hole at h; unfold d at v
  have k' : k a c≤i := by unfold k; omega
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le k'
  unfold k at l
  exact hi y (by omega) (hl _ f y (by omega) w)

theorem free0 (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Frame a c P) (p : P a) (q : ¬P (2*a)) : AFree a c P := by
  apply classify s ll hl f
  · rintro x _ ⟨_,_,⟨_,b,_,v,o⟩|⟨w,_⟩⟩
    · exact v.2 0 (by omega) p
    exact q w
  intro y _ h
  obtain ⟨b,_,v,o,_⟩ := h.minOdd
  exact v.2 0 (by omega) p

theorem leastU (m : MinB a P b) : U a P (b+1)=1 := by
  apply popSingle (by omega) (by omega) m.1
  intro z l r p
  by_cases v : z=a+b
  · exact v
  exact False.elim (m.2 (z-a) (by omega) (by rwa [show a+(z-a)=z by omega]))

theorem noC (v : ∀ z, P z → z<2*a) (x : Nat) : T a P x=0 :=
  pop0 (by intro z l _ p; have := v z p; omega)

theorem firstOutside (s : Size a c) (ll : LowLaw a c) (f : Frame a c P)
    (v : ∀ z, P z → z<2*a) (u : AFree a c P)
    (m : MinB a P b) (r : b<c-2) (odd : b%2=1)
    (bw : pop P (a+(c-2)) (2*a)%2=1) :
    ∃ y, a+(c-2)≤y ∧ y<a+k a c+(b+1) ∧ P y := by
  have := s.width; have := s.offset
  apply Classical.byContradiction; intro no
  have d : H a c P (b+1)%2=1 := by
    have g : pop P (a+(c-2)) (a+k a c+(b+1))=0 :=
      pop0 (fun y l r p => no ⟨y,l,r,p⟩)
    rw [Gap.add _ (j:=a+k a c+(b+1)) (by unfold k; omega) (by unfold k; omega),
      g,Nat.zero_add] at bw
    exact bw
  exact u (b+1) (by omega) ((ll _ f _ (by omega)).mpr
    ⟨by rw [leastU m],d,.inl ⟨noC v _,b,by omega,m,odd⟩⟩)

theorem transport (s : Size a c) (ll : LowLaw a c) (f : Frame a c P)
    (v : ∀ z, P z → z<2*a) (u : AFree a c P)
    (t : LowTest a c (cut a c P y) x) (r : x<c-1)
    (l : a+x≤y) (h : y<a+k a c+x) : False := by
  have := s.width; have := s.offset
  have us : U a (cut a c P y) x = U a P x := cPop (by omega) (by omega)
  have hs : H a c (cut a c P y) x = H a c P x := cPop (by omega) (by omega)
  obtain ⟨n,o,⟨_,b,j,m,odd⟩|⟨w,_⟩⟩ := t
  · have mb : MinB a P b := ⟨m.1.1,fun i d p => m.2 i d (survives p (by omega) (by omega))⟩
    exact u x (by omega) ((ll _ f x r).mpr
      ⟨by omega,by omega,.inl ⟨noC v x,b,j,mb,odd⟩⟩)
  have := v _ w.1; omega

theorem maxPoint {l : Nat} (w : pop P l r≠0) :
    ∃ i, l≤i ∧ i<r ∧ P i ∧ ∀ z, i<z → z<r → ¬P z := by
  induction r with
  | zero => exact False.elim (w rfl)
  | succ r ih =>
    by_cases g : l≤r ∧ P r
    · exact ⟨r,g.1,by omega,g.2,by intro z v b; omega⟩
    have v : ∀ z, l≤z → z<r+1 → P z → z<r := by
      intro z b d p
      have ne : z≠r := fun k => g (k ▸ (show l≤z ∧ P z from ⟨b,p⟩))
      omega
    have ne : pop P l r≠0 := by
      obtain ⟨i,k,u,p⟩ := popPoint w
      exact fun h => popVoid h k (v _ k u p) p
    obtain ⟨i,b,c,p,j⟩ := ih ne
    exact ⟨i,b,by omega,p,fun z u h q => j _ u (v _ (by omega) h q) q⟩

#print axioms free0

end
end NearPass.Hall
