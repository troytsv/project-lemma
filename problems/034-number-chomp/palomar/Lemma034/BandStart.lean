module

public import Lemma034.BandHoles

@[expose] public section

namespace Chomp.Band
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V R A B C D E W X M Z : Pool} {m d h N x y i j k a b p q r z : Nat}
variable {P Y : Bool → Pool} {l : List Nat} {f v : Nat → Nat} {K : Chain.Arena}
variable {J g : Nat} {T G : Pool}

namespace Layout
variable (t : Layout E W T J g)
include t

theorem base (v : m%2=0) (large : 78*J+g≤m) :
    Base (game J m E W) (bands J E W) m (54*J) (24*J+g) where
  form := rfl
  zero := .inl rfl
  full := fun _ b => .inr (.inr (.inr b))
  thin := by
    rintro i b (e|⟨a,u,e⟩|⟨a,u,e⟩|e)
    · omega
    · have := t.low _ u
      omega
    · have := t.high _ u
      omega
    omega
  me := v
  de := by omega
  he := by have := t.edge; omega
  lt := by have := t.edge; omega
  pad := by omega
  short := fun _ _ u q w => (t.labels.mpr (t.shortPair u q w)).2.2

theorem number :
    num (54*J) (target (bands J E W)) = num (6*J) T :=
  shift_count (n:=48*J) (by omega) (fun _ _ => t.holes)
    (fun _ c => by have := t.tRange c; omega)

theorem active : engaged (bands J E W) i ↔
    shift (24*J) (fun p => E p ∧ ∃ j, T j ∧ hits E p j) i := by
  have v := t.base (m:=80*J) (by omega) (by have := t.edge; omega)
  rw [v.incident,t.labels]
  constructor
  · rintro ⟨⟨p,c,rfl⟩,j,a,l⟩
    obtain ⟨k,b,rfl⟩ := t.holes.mp a
    exact ⟨p,⟨c,k,b,(t.linked c b).mp l⟩,rfl⟩
  rintro ⟨p,⟨c,k,b,u⟩,rfl⟩
  exact ⟨⟨_,c,rfl⟩,_,t.holes.mpr ⟨_,b,rfl⟩,(t.linked c b).mpr u⟩

theorem support :
    num (54*J) (engaged (bands J E W)) =
    num (6*J) (fun p => E p ∧ ∃ j, T j ∧ hits E p j) :=
  shift_count (n:=24*J) (by omega) (fun _ _ => t.active)
    (fun _ c => by have := t.low _ c.1; omega)
end Layout
end Chomp.Band
