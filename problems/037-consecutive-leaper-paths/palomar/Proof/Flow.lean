module

public import Proof.Through

@[expose] public section

namespace Thin.Wide.Fabric
open Site

variable {r n a k i : Nat} {l t x : Int} {P : Site → Prop}
variable (F : Fabric r n a l t)
include F in
theorem under (c : core r x) : inside r l t x := by
  have := F.dim.left
  have := F.dim.right
  unfold inside core at *
  omega

def heart (P : Site → Prop) (a : Nat) (l : Int) := see P a l 1 0

variable (stable : ∀ ⦃u v⦄, F.edge u v → (P u ↔ P v))
include stable

theorem center (b : 1≤i) (c : i≤2) (hx : inside r l t x)
    (e : x%2=lineParity a l i) : read P l i x ↔ heart P a l :=
  (view P b c e).symm.trans
    (F.join.total _ (along stable (by have := F.large; omega)) (F.meet stable) x hx)

theorem interior (lo : 1≤i) (hi : i<r) (bx : core r x)
    (e : x%2=lineParity a l i) : read P l i x ↔ heart P a l := by
  by_cases z : i=1
  · exact F.center stable lo (by omega) (F.under bx) e
  have j : 0≤x/2 ∧ x/2<2*(r:Int)+2 := by unfold core at *; omega
  have m := F.to_second stable (by omega) hi _ j.1 j.2
  unfold strand at m
  rw [show 2*(x/2)+lineParity a l i=x by omega] at m
  exact m.trans (F.center stable (i:=2) (by decide) (by decide)
    (F.under (by unfold core lineParity at *; omega)) (by unfold lineParity; omega))

theorem central_layer (lo : 1≤k) (hi : k+1<r) (bx : core r x) :
    see P a l k x ↔ heart P a l := by
  by_cases h : x%2=lineParity a l k
  · exact (view P (Nat.le_refl k) (by omega) h).trans (F.interior stable lo (by omega) bx h)
  have e : x%2=lineParity a l (k+1) := by unfold lineParity at *; omega
  exact (view P (Nat.le_succ k) (by omega) e).trans (F.interior stable (by omega) hi bx e)

theorem whole {i : Nat} {x : Int} (hi : i≤r) (bx : inside r l t x)
    (e : x%2=lineParity a l i) : read P l i x ↔ heart P a l := by
  have hr := F.large
  by_cases edge : i=0
  · subst i
    apply (view P (Nat.le_refl 0) (by omega) e).symm.trans
    refine F.top.fill _ (along stable (by omega)) _ ?_ x bx e
    intro y j p
    have h : y%2=lineParity a l 1 := by unfold lineParity at *; omega
    exact (view P (show 0≤(1 : Nat) by decide) (by decide) h).trans
      (F.interior stable (by decide) (by omega) j h)
  by_cases bot : i=r
  · subst i
    apply (view P (k:=r-1) (by omega) (by omega) e).symm.trans
    refine F.bot.fill _ (along stable (by omega)) _ ?_ x bx e
    intro y j p
    have h : y%2=lineParity a l (r-1) := by unfold lineParity at *; omega
    exact (view P (Nat.le_refl _) (by omega) h).trans
      (F.interior stable (by omega) (by omega) j h)
  by_cases mid : i≤2
  · exact F.center stable (by omega) mid bx e
  by_cases main : core r x
  · exact F.interior stable (by omega) (by omega) main e
  apply (view P (k:=i-1) (by omega) (by omega) e).symm.trans
  exact (F.middle (i-1) (by omega) (by omega)).fill _ (along stable (by omega)) _
    (fun _ j => F.central_layer stable (by omega) (by omega) j) x bx main
    (by rw [show i-1+1=i by omega]; exact e)

theorem unified {z} (g : F.node z) : P z ↔ heart P a l := by
  have key {j s : Nat} (h : F.node (mark j s)) : P (mark j s) ↔ heart P a l := by
    obtain ⟨hi,hx,p⟩ := h
    have d := F.length
    have e := F.whole stable (x:=(s:Int)-l) hi (by unfold inside; omega) (by unfold lineParity; omega)
    unfold read at e
    rwa [show ((s:Int)-l+l).toNat=s by omega] at e
  cases z with
  | mark => exact key g
  | aux k y =>
    obtain ⟨b,x,z,p⟩ := g
    have h := F.pin_edge b (pin.first p)
    rw [show ((y:Int)-l+l).toNat=y by omega] at h
    exact (stable h).symm.trans (key (F.left h))

end Thin.Wide.Fabric
