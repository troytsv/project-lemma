/- Pull the visit numbers of the original simple path back to the folded
   marks and exterior keys. There is no occupancy assumption on the keys. -/
module

public import Proof.VisitOrder

@[expose] public section

namespace Thin.Loss
open Zebra Fold

variable {r d n m : ℕ} {a : Int} {f : Fin m → Cell (3*r+1) n}

theorem sample_of_unused (hr : 3≤r) (hd : d=1 ∨ d=2) (hn : n=3*r+1+d)
    (p : IsPath (Leap r) f) (ht : m=2*(r+1)*n)
    (k : Fin m) (pair : Middle (f k) ∧ Middle (f (turn k)))
    (ha : 0≤a ∧ a≤1) (avoid : Unused d f k a) :
    Nonempty (Board r d a) := by
  obtain ⟨full,ends,l,_,one⟩ := open_shape hr (by omega) p ht
  have hkl := (one k).1 pair
  subst l
  obtain ⟨M,mread,_⟩ := clock (fun x (i : Fin m) => MarkAt a x (f i))
    (fun _ _ _ u v => p.1 (MarkAt.cell u v))
  obtain ⟨A,aread,seen⟩ := clock (fun x (i : Fin m) => AuxAt a x (f i))
    (fun _ _ _ u v => p.1 (AuxAt.cell u v))
  have stamp (x : Dot) (h : ink r d a x) :
      ∃ i : Fin m, MarkAt a x (f i) ∧ M x=(i.val : Int)+1 := by
    obtain ⟨v,vx⟩ := mark_cell hn h
    obtain ⟨i,hi⟩ := full v (vx.data ha h).1
    have ix : MarkAt a x (f i) := by rwa [hi]
    exact ⟨i,ix,mread x i ix⟩
  refine ⟨⟨by omega,by omega,ha,M,A,?_,?_,?_,?_,?_⟩⟩
  · intro x hx
    obtain ⟨i,_,t⟩ := stamp x hx
    omega
  · intro x y hx hy eq
    obtain ⟨i,xi,ti⟩ := stamp x hx
    obtain ⟨j,yj,tj⟩ := stamp y hy
    have h : i=j := Fin.ext (by omega)
    subst j
    exact xi.index yj hr hd hx hy
  · intro x y hx hy positive eq
    obtain ⟨i,xi⟩ := seen x positive
    obtain ⟨j,yj⟩ := seen y (by omega)
    rw [aread x i xi,aread y j yj] at eq
    have h : i=j := Fin.ext (by omega)
    subst j
    exact AuxAt.index xi yj hx hy
  · intro x y hx hy near
    obtain ⟨i,xi,ti⟩ := stamp x hx
    obtain ⟨j,yj⟩ := seen y near.1
    apply visit_leg hx hy xi yj
    unfold hits at near
    rw [ti,aread y j yj] at near
    rcases near.2 with h | h
    · exact p.2 i j (by omega)
    exact backwards (p.2 j i (by omega))
  intro x hx u
  obtain ⟨i,xi,ti⟩ := stamp x hx
  obtain ⟨mid,same,o⟩ := xi.data ha hx
  have safe : ¬ (i=k ∨ i=turn k) := fun h => avoid i h same o
  obtain ⟨j,e,out,tj⟩ := beside_visit p ends one i mid safe u
  have flip := tone_flip e
  obtain ⟨q,hq,yj⟩ := aux_cell (a:=a) hn out (by omega)
  refine ⟨q,hq,?_,?_⟩
  · rw [aread q j yj]
    omega
  rw [aread q j yj,ti]
  exact tj

/-- One family has no exceptional endpoint in an outer column. Its inked
    marks have both of their neighbours among the physical exterior keys. -/
theorem sample (hr : 3≤r) (hd : d=1 ∨ d=2) (hn : n=3*r+1+d)
    (p : IsPath (Leap r) f) (ht : m=2*(r+1)*n) :
    ∃ a : Int, Nonempty (Board r d a) := by
  obtain ⟨_,_,k,next,one⟩ := open_shape hr (by omega) p ht
  have pair := (one k).2 rfl
  obtain ⟨a,ha,avoid⟩ := unused_family hd hn p k next pair
  exact ⟨a,sample_of_unused hr hd hn p ht k pair ha avoid⟩

end Thin.Loss
