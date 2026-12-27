module

public import Proof.Coordinates

@[expose] public section

namespace Thin.Fold
open Site

def mirror (r n : Nat) : Site → Site
  | mark i x => mark (r-i) (n-1-x)
  | aux l y => aux (r-1-l) (n-1-y)

variable {r n a b : Nat} {A : Trace Site} {x y : Site}

theorem inverse (h : Fits a 0 n r x) : mirror r n (mirror r n x) = x := by
  cases x <;> simp only [Fits,mirror,mark.injEq,aux.injEq] at h ⊢ <;> omega

theorem mirrored (F : Strip r a 0 n r A) (ha : a<2) (hb : b=(a+r+n-1)%2) :
    ∃ B : Trace Site, Strip r b 0 n r B ∧
      ∀ ⦃u v⦄, A.Edge u v → B.Edge (mirror r n u) (mirror r n v) := by
  have inj : ∀ ⦃u v⦄, A.Has u → A.Has v → mirror r n u = mirror r n v → u = v := by
    intro u v hu hv e
    exact (inverse (F.inside hu)).symm.trans ((congrArg (mirror r n) e).trans (inverse (F.inside hv)))
  refine ⟨A.map _ inj,⟨?_,?_,?_⟩,fun _ _ e => Trace.map_edge e⟩
  · intro u t
    obtain ⟨z,hz,rfl⟩ := Trace.map_has.mp t
    have q := F.inside hz
    cases z <;> simp only [Fits,mirror] at q ⊢ <;> omega
  · intro i z hi l g p
    apply Trace.map_has.mpr
    exact ⟨mark (r-i) (n-1-z),F.covers _ _ (by omega) (by omega) (by omega) (by omega),
      inverse (a:=b) (x:=mark i z) ⟨hi,l,g,p⟩⟩
  rintro _ _ ⟨i,j,hi,hj,d,rfl,rfl⟩
  have e : A.Edge (A.f i) (A.f j) := ⟨i,j,hi,hj,d,rfl,rfl⟩
  have h := F.inside e.left
  have t := F.inside e.right
  have q := F.legal e
  change Near r (mirror r n (A.f i)) (mirror r n (A.f j))
  generalize A.f i=u at h q ⊢
  generalize A.f j=v at t q ⊢
  cases u <;> cases v <;> simp only [Near,Fits,Reach,mirror] at h t q ⊢ <;> omega

end Thin.Fold
