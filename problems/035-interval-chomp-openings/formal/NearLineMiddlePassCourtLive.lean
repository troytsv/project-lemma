import NearLineMiddlePassCourtD
namespace NearPass.Wing
open Interval NearRim Band Hall
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


def Pattern (a c : Nat) (P : Board) :=
  ¬P (3*a) ∧ pairs P (3*a+1) (3*a+(c-3))

theorem Court.applyLive (s : Size a c) (f : Court a c P) (h : Pattern a c P)
    (j : r<c-2) (o : r%2=1)
    (t : (x=a+(r+1) ∧ y=a+r ∧ r+1<c-2) ∨ (x=2*a+r ∧ y=2*a+(c-2))) :
    Loss a c off (duo a c P x y) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  let Q := duo a c P x y
  have c₀ : ∀ z, 2*a≤z → z<3*a → (Q z ↔
      z<2*a+r ∨ (x=2*a+r ∧ 2*a+r<z ∧ z<2*a+(c-2))) := by
    intro z l r
    unfold Q; rw [duoEq,f.zone _ l r];unfold D
    omega
  have b : ∀ z, a≤z → z<a+(c-2) → (Q z ↔ z≠x ∧ z≠y) := by
    intro z l t'
    unfold Q; rw [duoBefore (by omega) (by omega),and_iff_right (f.before s l t')]
  have d : ∀ z, 3*a≤z → (Q z ↔ P z ∧ z<3*a+r) := by
    intro z l
    unfold Q;rw [duoEq];apply and_congr_right;intro p
    have := f.roof _ l p;unfold D;omega
  have tail : ∀ z, a+k a c≤z → z<2*a → Q z := by
    intro z l r
    unfold k at l
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.right _ l r)
  have cnt : above a Q%2=1 ∧ U a Q (c-2)%2=0 := by
    have := f.odd;have := f.total s
    rcases t with ⟨rfl,rfl,k⟩|⟨rfl,rfl⟩
    · have v := f.left (r+1) (by omega)
      have v' := f.left r (by omega)
      have n : pop Q a (2*a)+2=above a P := duoCount (a:=a) v v' (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) c
      have n' : pop Q a (a+(c-2))+2=U a P (c-2) := duoCount (a:=a) v v' (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) c
      change pop Q a (2*a)%2=1 ∧ pop Q a (a+(c-2))%2=0;omega
    have n : above a Q=above a P := popEq (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))
    have n' : U a Q (c-2)=U a P (c-2) := popEq (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))
    omega
  apply Live.win s (r:=r)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),by omega,j,o,?_,
    (b _ (by omega) (by omega)).mpr (by omega),(c₀ _ (by omega) (by omega)).mpr (by omega),
    fun p=>by have := (c₀ _ (by omega) (by omega)).mp p;omega,
    tail _ (by unfold k;omega) (by omega),tail _ (by unfold k;omega) (by omega),
    cnt.1,cnt.2,?_,?_,?_,?_,?_⟩
  · intro z p
    by_cases u : 3*a≤z
    · have := (d _ u).mp p
      have ne : z≠3*a := fun e => h.1 (e ▸ p.1.1)
      omega
    by_cases m : z<2*a
    · omega
    have := (c₀ _ (by omega) (by omega)).mp p;omega
  · by_cases g : x=a+(r+1)
    · -- The B split only applies before the last low B.
      have v : r+2<c-2 := by omega
      refine ⟨r+2,by omega,v,(b _ (by omega) (by omega)).mpr (by omega),by omega,?_⟩
      intro i j k p;have := (b _ (by omega) (by omega)).mp p;omega
    exact ⟨r,by omega,j,(b _ (by omega) (by omega)).mpr (by omega),o,by intro i l u;omega⟩
  · intro i l u z;change Q i ↔ Q (i+1)
    rw [b _ (by omega) (by omega),b _ (by omega) (by omega)];omega
  · intro i l u z;change Q i ↔ Q (i+1)
    rw [c₀ _ (by omega) (by omega),c₀ _ (by omega) (by omega)];omega
  · intro i l u z;change Q i ↔ Q (i+1)
    rw [d _ (by omega),d _ (by omega),h.2 i l (by omega) z];apply and_congr_right;intro _;omega
  change pop Q (2*a+r) (2*a+(c-2))%2=0
  by_cases k : x=2*a+r
  · rw [Gap.add _ (j:=2*a+r+1) (by omega) (by omega),
      pop0 (r:=2*a+r+1) (by intro z l r p;have := (c₀ _ (by omega) (by omega)).mp p;omega),
      popfull (l:=2*a+r+1) (fun _ _ _=>(c₀ _ (by omega) (by omega)).mpr (by omega))]
    omega
  rw [pop0 (by intro z j l p;have := (c₀ _ (by omega) (by omega)).mp p;omega)]

end
end NearPass.Wing
