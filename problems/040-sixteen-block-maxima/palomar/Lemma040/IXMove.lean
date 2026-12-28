module

public import Lemma040.IXSpec
public import Lemma040.SLTransport
public import Lemma040.GLBase
public import Lemma040.TetraDefs

@[expose] public section

namespace Capacity16.IntegerExit
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 1400000

/-- The three exact alternatives are the literal families consumed by the prices. -/
theorem presentations :
    Heavy16.Certificate.pencils7 = Pencil7.pencils7 ∧
    Heavy16.Certificate.grid7 = Grid.grid7 ∧
    Heavy16.Certificate.fourth7 = Tetra.seven := by
  exact ⟨rfl, rfl, Heavy16.Certificate.models.2.2.2.1.symm⟩

/-- Use the permutation witnessing Forms on the whole positive support.
    Pull the weight back by its inverse, including on unused masks. -/
theorem transport {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat}
    (h : Weighted k v A w) (f : Equiv.Perm Nat) (fix : Heavy.Global.fixes f) :
    Weighted k v (Heavy.Global.send f A) (Pencil7.pull f w) ∧
    (∀ S : Finset Nat, Pencil7.pull f w (S.image f) = w S) ∧
    (∀ i : Nat, Weighted.load (Heavy.Global.send f A) (Pencil7.pull f w) (f i) =
      Weighted.load A w i) ∧
    Weighted.fours (Heavy.Global.send f A) = Heavy.Global.send f (Heavy.Global.fours A) :=
  ⟨Pencil7.reweight f fix h, Pencil7.pull_apply f w,
    Pencil7.load_send f A w, Pencil7.permute_fours f A⟩

end Capacity16.IntegerExit
