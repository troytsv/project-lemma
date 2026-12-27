module

public import Lemma034.DrumRows

@[expose] public section

namespace Chomp.Loom.Drum

variable {Z : Chain.Net} {D : Grid Z}

def bitTest (switch : Switches D) : Row → Nat → Bool
  | .act i, t => decide (10 ≤ t) && switch.light i (t - 10)
  | .pad, t => decide (t = 9)
  | .port j _, t => decide (kind t ∈ fixed j)
  | .strip h _ _, t => decide (kind t ∈ panel h.b)

theorem bit_correct (switch : Switches D) {r : Row} (valid : D.valid r) (t : Nat) :
    bitTest switch r t = true ↔ D.bit r t := by
  cases r with
  | act i =>
    have bound : i ≤ Z.n := valid
    simp [bitTest, Grid.bit, switch.right i bound]
  | pad => simp [bitTest, Grid.bit]
  | port j c => simp [bitTest, Grid.bit]
  | strip h s l => simp [bitTest, Grid.bit]

def loneTest (switch : Switches D) (j : Nat) : Bool :=
  (vertexIds Z).any fun i =>
    switch.light i j && (vertexIds Z).all (fun k =>
      if switch.light k j then decide (k = i) else true)

theorem lone_correct (switch : Switches D) (j : Nat) :
    loneTest switch j = true ↔ D.lone j := by
  constructor
  · intro accepted
    obtain ⟨i, member, both⟩ := List.any_eq_true.mp accepted
    obtain ⟨lit, unique⟩ := Bool.and_eq_true_iff.mp both
    have bound := mem_vertexIds.mp member
    refine ⟨i, bound, (switch.right i bound j).mp lit, ?_⟩
    intro k hk light
    have checked := List.all_eq_true.mp unique k (mem_vertexIds.mpr hk)
    simpa [(switch.right k hk j).mpr light] using checked
  · rintro ⟨i, hi, light, unique⟩
    apply List.any_eq_true.mpr
    refine ⟨i, mem_vertexIds.mpr hi, Bool.and_eq_true_iff.mpr
      ⟨(switch.right i hi j).mpr light, List.all_eq_true.mpr ?_⟩⟩
    intro k member
    have hk := mem_vertexIds.mp member
    by_cases lit : switch.light k j = true
    · simpa [lit] using unique k hk ((switch.right k hk j).mp lit)
    · simp [lit]

def markedTest (switch : Switches D) (t : Nat) : Bool :=
  decide (t ∈ Circuit.ink) || (decide (t = 9) && decide (Z.n % 2 = 0)) ||
    (decide (10 ≤ t) && loneTest switch (t - 10))

theorem marked_correct (switch : Switches D) (t : Nat) :
    markedTest switch t = true ↔ D.marked t := by
  simp [markedTest, Grid.marked, lone_correct, or_assoc]

end Chomp.Loom.Drum
