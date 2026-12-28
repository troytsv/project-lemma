module

public import Lemma040.Step

@[expose] public section

namespace Cov.Pack

/-- Words are hints only. The checker uses all 16 low bits as a candidate mask. -/
def low (n : Nat) := n &&& 65535

def decode (n data : Nat) : List Nat :=
  match n with
  | 0 => []
  | n+1 => low data :: decode n (data >>> 16)

def denom (n : Nat) := low (n >>> 16)
def ys (A : List Nat) (n : Nat) := decode (A.length + 1) (n >>> 32)

def link (A : List Nat) (B : List (List Nat)) (n : Nat) : Bool :=
  match B[n >>> 80]? with
  | some T => renameOK (n >>> 16) (low n :: A) T
  | none => false

theorem linked {A B n} (ok : link A B n = true) : ∃ T ∈ B, Renamed (low n :: A) T := by
  unfold link at ok
  split at ok
  next T eq => exact ⟨T, List.mem_of_getElem? eq, rename_sound ok⟩
  next => contradiction

/-- The two lists can be independently shuffled. Their union must cover every
    eligible addition. Each map refers directly to a supplied target family. -/
def audit (test : Nat → Nat → List Nat → Nat → List Nat → Bool)
    (p q : Nat) (A : List Nat) (B : List (List Nat)) (cuts images : List Nat) : Bool :=
  includes A (cuts.map low ++ images.map low) &&
    (cuts.all (fun n => test p q (low n :: A) (denom n) (ys A n)) &&
     images.all (link A B))

theorem sound {test : Nat → Nat → List Nat → Nat → List Nat → Bool}
    (spec : ∀ p q A d s, test p q A d s = dual p q A d s)
    {p q A B cuts images}
    (ok : audit test p q A B cuts images = true) : Routes p q A B := by
  intro x g
  obtain ⟨complete, h⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨cut, maps⟩ := Bool.and_eq_true_iff.mp h
  have mem := includes_sound (xs := cuts.map low ++ images.map low) complete x g
  rcases List.mem_append.mp mem with c | m
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp c
    refine Or.inl ⟨denom n, ys A n, ?_⟩
    rw [← spec]
    exact List.all_eq_true.mp cut n hn
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp m
    exact Or.inr (linked (List.all_eq_true.mp maps n hn))

theorem direct {p q A B cuts images}
    (ok : audit dual p q A B cuts images = true) : Routes p q A B :=
  sound (fun _ _ _ _ _ => rfl) ok

end Cov.Pack
