module

public import Proof.LinearRope
public import Proof.Coordinates
public import Proof.CoordinatesTwo
public import Proof.Strand

@[expose] public section

namespace Thin.Cord
open ThinWrap Fold Loss

def ink (x : Dot) : Place := if x.1%2=0 then .inl (readH x) else .inr (readV x)
def mapBack : Place → Dot
  | .inl p => H p
  | .inr q => Vsite q

theorem inkH (p : Dot) : ink (H p)=.inl p := by
  rw [ink,ite_eq_left (show (H p).1%2=0 by simp [H]), backH]
theorem inkV (q : Dot) : ink (Vsite q)=.inr q := by
  rw [ink,ite_eq_right (show ¬(Vsite q).1%2=0 by simp only [Vsite];omega),backV]
theorem recovery {v : Dot} (e : (v.1+v.2)%2=1) : mapBack (ink v) = v := by
  rw [ink]; split <;> simp only [mapBack,H,Vsite,readH,readV,Prod.ext_iff] <;> omega

private theorem legal (r a : Int) {u v : Place} (e : diag (mapBack u) (mapBack v)) :
    Step (Leg r a) u v := by
  rcases u with p|q <;> rcases v with x|y
  · simp only [mapBack,diag,H] at e;omega
  · have h := diagHV.mp e
    change Leg _ _ p y
    unfold Leg col; split <;> omega
  · have h := diagHV.mp e.flip
    change Leg _ _ x q
    unfold Leg col; split <;> omega
  simp only [mapBack,diag,Vsite] at e;omega

def lock (A : Zone) (s t : Dot) : Wire := fun p q =>
  A (Vsite q) ∧ Vsite q≠s ∧ Vsite q≠t ∧
   ∃ z, ∀ u, A u → diag (Vsite q) u → u = H p ∨ u=z

theorem diamondLine {A : Zone} {s t : Dot} (r a : Int) (L : Peel.Rope A s t)
    (b : ∀ u, A u → (u.1+u.2)%2=1) :
    Strand r a (fun p => A (H p)) (fun q => A (Vsite q)) (ink s) (ink t) (lock A s t) := by
  obtain ⟨Q,fs,ft,mem,step⟩ := L.ordered
  have back : ∀ {x}, Q.Has x → mapBack (ink x)=x := fun {x} h => recovery (b _ ((mem x).mp h))
  have inj : ∀ ⦃u v⦄, Q.Has u → Q.Has v → ink u=ink v → u=v :=
    fun u v f g e => (back f).symm.trans ((congrArg mapBack e).trans (back g))
  have read {x} (j : (Q.map ink inj).Has x) : A (mapBack x) := by
    obtain ⟨i,f,rfl⟩ := Trace.map_has.mp j
    rw [back f]
    exact (mem _).mp f
  refine ⟨Q.map ink inj,⟨congrArg ink fs,congrArg ink ft,?_,fun _ h => read h,?_⟩,?_⟩
  · intro p
    exact ⟨fun e => read e,fun e => Trace.map_has.mpr ⟨H p,(mem _).mpr e,inkH _⟩⟩
  · rintro _ _ ⟨i,j,hi,hj,d,rfl,rfl⟩
    have edge : Q.Step (Q.f i) (Q.f j) := ⟨i,j,hi,hj,d,rfl,rfl⟩
    change Step _ (ink (Q.f i)) (ink (Q.f j))
    apply legal
    rw [back edge.edge.left,back edge.edge.right]
    exact step edge
  rintro p q ⟨d,ne,nu,z,only⟩
  obtain ⟨v,w,n,u,h⟩ := Trace.two_steps ((mem _).mpr d) (by rw [fs]; exact ne) (by rw [ft];exact nu)
  have meet : Q.Step (Vsite q) (H p) := by
    rcases only v ((mem _).mp u.edge.right) (step u) with f|f
    · exact f ▸ u
    rcases only w ((mem _).mp h.edge.right) (step h) with e|e
    · exact e ▸ h
    exact False.elim (n (f.trans e.symm))
  obtain ⟨i,j,hi,hj,c,k,l⟩ := meet.symm
  exact ⟨i,j,hi,hj,c,(congrArg ink k).trans (inkH _),(congrArg ink l).trans (inkV _)⟩

end Thin.Cord
