module

public import Lemma034.SlateNet

@[expose] public section

namespace Chomp.Table
open Numbers Series Fan Exchange Box Spikes Actual Fence Garden Band Circuit
variable {S C D E W T X M G U V A B : Pool} {J d m N x y i j k p q r a b : Nat}
variable {L I R : List Nat} {f g w v h : Nat → Nat}
variable {P Y : Bool → Pool} {K : Chain.Arena} {Z : Chain.Net}
theorem Print.toGame (c : Print E X C J a Z v) (l : Site S E W T J d m)
    (t : subset C T) : Match.Encodes S (shift (bot J m) X) (shift (top J m) C)
      (endN J d m) (bot J m+a) Z (push (bot J m) v) := by
  have b := c.bound _ c.key
  have e (i : Nat) (t : i<Z.n) := c.bound _ (c.slots i t).1
  have r : subset (rest E C a) T := fun _ h => t _ h.1
  refine ⟨⟨a,c.key,rfl⟩,⟨fun _ u => l.bdL (e _ u),
    fun i j u w z => c.index i j u w (Nat.add_left_cancel z)⟩,?_,?_,?_,?_,?_,?_⟩
  · intro x
    constructor
    · rintro ⟨⟨p,z,rfl⟩,u⟩
      obtain ⟨i,w,rfl⟩ := c.cover _ z (fun h => u (congrArg (bot J m+·) h))
      exact ⟨i,w,w,rfl⟩
    rintro ⟨i,w,_,rfl⟩
    exact ⟨⟨_,(c.slots i w).1,rfl⟩,fun h => (c.slots i w).2 (Nat.add_left_cancel h)⟩
  · rw [l.single b t,l.amount (fun _ z => t _ z.1)]
    exact c.dim
  · intro i u
    rw [push,l.single (e i u) t,l.amount (fun _ z => t _ z.1)]
    exact c.row i u
  · intro i u
    rw [push,l.twice (e i u) b t,l.amount (fun _ z => t _ z.1)]
    exact c.head i u
  · intro i j u w _ _ z
    rw [push,push,l.cut b t,l.twice (e i u) (e j w) r,l.amount (fun _ z => r _ z.1)]
    exact c.link i j u w z
  intro i j k i' j' k' _ _ _ d₁ d₂ d₃ x y
  rw [push,push,l.cut b t,l.twice (e i i') (e j j') r] at y
  obtain ⟨s,Y,rfl⟩ := y
  exact fun h => c.small i j k i' j' k' d₁ d₂ d₃ _ Y
    ((l.row (e _ k') (r s Y.1)).mp h)
end Chomp.Table
