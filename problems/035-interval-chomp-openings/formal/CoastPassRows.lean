import CoastPassNorth
namespace Current.Wide.Arch.CoastPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n b x y i j r t : Nat} {P : Pos}
set_option maxHeartbeats 900000


theorem same (f : Room a c (3*a) P)
    (full : ∀ z, z<b → Physical.Board a c z → P z)
    (lx : 2*a≤x) (ux : x<3*a) (ly : 2*a≤y) (uy : y<3*a)
    (c₀ : ∀ z, b≤z → D a c x z ∨ D a c y z)
    (w : Answer a c (Physical.Board a c) x y) : Answer a c P x y := by
  have eq : duo a c P x y=duo a c (Physical.Board a c) x y := by
    funext z;apply propext
    refine ⟨fun h=>⟨⟨f.ok.1 z h.1.1,h.1.2⟩,h.2⟩,fun h=>⟨⟨full z ?_ h.1.1,h.1.2⟩,h.2⟩⟩
    exact Nat.lt_of_not_ge fun v=>(c₀ z v).elim h.1.2 h.2
  exact f.pairOn lx ux ly uy w.2.1.2 (by rw [eq];exact w.2.2)

theorem lowFull (s : Size a c k n) (f : Room a c (3*a) P)
    (z : Nat) (v : z<3*a) (d : Physical.Board a c z) : P z := by
  obtain ⟨p,h⟩:=d
  rw [←Physical.monoid s.region.2.1,Interval.member s.region] at h
  by_cases x : z<2*a
  · exact f.gen _ (by omega) (by omega)
  exact f.haveAt _ (by omega) v

theorem basePair (s : Size a c k n) (e : n%2=0) (f : Room a c (3*a) P) :
    Answer a c P (2*a) (2*a+n) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  have g:=frontRoom s.region (by omega : 2*a≤3*a+n) (whole _ _ _ (Physical.Board a c))
  exact same f (lowFull s f) (by omega) (by omega) (by omega) (by omega)
    (by intro z u; unfold D;omega) (initialD s e g (by omega))

theorem plain (s : Size a c k n) (e : n%2=0) (f : Room a c (3*a) P)
    (l : n<t) (u : t≤k) :
    Answer a c P (2*a+t) (2*a) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  have g:=frontRoom s.region (by omega : 2*a≤3*a+n) (whole _ _ _ (Physical.Board a c))
  exact same f (lowFull s f) (by omega) (by omega) (by omega) (by omega)
    (by intro z u; unfold D;omega) (laterEven s e g (by omega) l u)

theorem pairD (s : Size a c k n) (e : n%2=0) (f : Room a c (3*a) P)
    (l : 1≤t) (u : t≤n) (q : ∀ z, z<t → P (3*a+z)) :
    Answer a c P (2*a+t) (2*a+k+t) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  have g:=frontRoom s.region (by omega : 2*a≤3*a+n) (whole _ _ _ (Physical.Board a c))
  apply same (b:=3*a+t) f _ (by omega) (by omega) (by omega) (by omega)
    (by intro z v; unfold D;omega) (diagonal s e g (by omega) l u)
  intro z v p
  by_cases h : z<3*a
  · exact lowFull s f z h p
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤z)
  exact q _ (by omega)

def board (a c : Nat) (P : Pos) (x y : Nat) := duo a c P (2*a+x) (2*a+y)

theorem rowD (f : Room a c (3*a) P)
    (x y z : Nat) (v : z<a) :
    board a c P x y (2*a+z) ↔ z≠x ∧ z≠y := by
  unfold board duo cut D
  have h:=f.haveAt (2*a+z) (by omega) (by omega)
  simp only [h,true_and]
  omega

theorem rowQ (s : Size a c k n) (x y z : Nat) (vx : x<a) (vy : y<a) (v : z<a)
    (q : ∀ t, t<a → (P (3*a+t) ↔ t≠i ∧ t≠j ∧ (t≠k+n ∨ P (3*a+(k+n))))) :
    board a c P x y (3*a+z) ↔ z≠i ∧ z≠j ∧ (z≠k+n ∨ P (3*a+(k+n))) ∧
      (z<x ∨ x+k<z) ∧ (z<y ∨ y+k<z) := by
  have :=s.sum
  unfold board duo cut D
  rw [q z v]
  constructor
  · rintro ⟨⟨⟨p,b,h⟩,r⟩,d⟩
    exact ⟨p,b,h,by omega,by omega⟩
  rintro ⟨p,b,h,r,d⟩
  exact ⟨⟨⟨p,b,h⟩,by omega⟩,by omega⟩

#print axioms pairD
end
end Current.Wide.Arch.CoastPass
