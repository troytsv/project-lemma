module

public import Lemma040.SLChanges

@[expose] public section

namespace Capacity16.Pencil7
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3000

def Short (x : Profile) := x.1 < 6 ∧ x.2.1 < 6 ∧ x.2.2 < 6

def order (d a b c : Nat) : Profile :=
  if d = 2 then (b,a,c) else if d = 3 then (a,c,b) else (a,b,c)

def step (d : Nat) (x : Profile) : Profile :=
  order d (mapMode d 0 x.1) (mapMode d 1 x.2.1) (mapMode d 2 x.2.2)

private theorem joinThree (F : Nat → Nat → Family) {d : Nat} (hd : d < 5)
    (a b c : Nat) :
    F (mapPair d 0) a ∪ F (mapPair d 1) b ∪ F (mapPair d 2) c =
      F 0 (order d a b c).1 ∪ F 1 (order d a b c).2.1 ∪ F 2 (order d a b c).2.2 := by
  have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · exact congrArg (· ∪ F 2 c) (union_comm (F 1 a) (F 0 b))
  · exact union_right_comm (F 0 a) (F 2 b) (F 1 c)
  · rfl

/-- Compose the three local equalities with the *same* relabeling. -/
theorem advance {d : Nat} (hd : d < 5) {x : Profile} (hx : Short x) :
    Short (step d x) ∧ send (act (forward d)) (upper x) = upper (step d x) ∧
      send (act (forward d)) (lower x) = lower (step d x) := by
  obtain ⟨_,p0,p1,p2⟩ := components hd
  obtain ⟨a,uA,lA⟩ := p0 _ (mem_range.mpr hx.1)
  obtain ⟨b,uB,lB⟩ := p1 _ (mem_range.mpr hx.2.1)
  obtain ⟨c,uC,lC⟩ := p2 _ (mem_range.mpr hx.2.2)
  refine ⟨?_,?_,?_⟩
  · unfold step order
    split
    · exact ⟨b,a,c⟩
    · split
      · exact ⟨a,c,b⟩
      · exact ⟨a,b,c⟩
  · unfold upper
    rw [send_union,send_union,uA,uB,uC]
    exact joinThree permit hd _ _ _
  · unfold lower
    rw [send_union,send_union,lA,lB,lC]
    exact joinThree need hd _ _ _

def follow : List Nat → Profile → Profile
  | [],x => x
  | d :: tail,x => follow tail (step d x)

def travel : List Nat → Nat → Nat
  | [],i => i
  | d :: tail,i => travel tail (act (forward d) i)

/-- Paths use the same order for physical labels and for the three modes.
    The terminal upper sets and required tests are both exact images. -/
theorem realize {path : List Nat} (ok : ∀ d ∈ path, d < 5)
    {x : Profile} (small : Short x) :
    ∃ e : Equiv.Perm Nat, Motion e ∧ (e : Nat → Nat) = travel path ∧
      send e (upper x) = upper (follow path x) ∧
      send e (lower x) = lower (follow path x) := by
  induction path generalizing x with
  | nil =>
      refine ⟨Equiv.refl Nat,Motion.refl,rfl,?_,?_⟩ <;> simp [follow,send]
  | cons d tail ih =>
      have hd := ok d List.mem_cons_self
      obtain ⟨e,m,same⟩ := ofValid (components hd).1
      obtain ⟨hs,up,dn⟩ := advance hd small
      obtain ⟨f,n,rest,uu,ll⟩ := ih (fun i hi => ok i (List.mem_cons_of_mem d hi)) hs
      refine ⟨e.trans f,m.trans n,?_,?_,?_⟩
      · funext i
        change f (e i) = travel tail (act (forward d) i)
        rw [same,rest]
      · rw [send_comp,same,up,uu,follow]
      · rw [send_comp,same,dn,ll,follow]

abbrev Route := Nat × List Nat

def Target (x : Profile) (z : Route) : Prop :=
  z.1 < 16 ∧ (∀ d ∈ z.2, d < 5) ∧ follow z.2 x = code z.1

instance (x : Profile) (z : Route) : Decidable (Target x z) := by
  unfold Target
  infer_instance

def route (ws : List Route) (b c : Nat) : Route := ws[6*b+c]?.getD (16,[])

theorem Target.maps {x : Profile} {z : Route} (h : Target x z) (s : Short x) : Maps x := by
  obtain ⟨e,m,_,up,dn⟩ := realize h.2.1 s
  rw [h.2.2] at up dn
  exact ⟨z.1,e,h.1,m,up,dn⟩

end Capacity16.Pencil7
