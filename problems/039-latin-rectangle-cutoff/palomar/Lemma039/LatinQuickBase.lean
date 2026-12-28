module

public import Lemma039.Decay
public import Lemma039.Resample
public import Lemma039.LatinShortIdentity

@[expose] public section

open Finset LatinGrid LatinShort
noncomputable section
namespace LatinQuick

abbrev Keys (N : ℕ) := Fin N → Fin N

variable {N k : ℕ}
def bit (s : ℕ) (u : Fin N) : ℕ := if u.val < s then 1 else 0
def sample (s : ℕ) (g : Keys N) : Finset (Fin N) := univ.filter fun z => (g z).val < s

def discrepancy (P : Layout k N) (s : ℕ) (T : Finset (Fin N)) (i : Fin k) (u : ℕ) : ℚ :=
  ((T.filter (fun z => (P i z).val < u)).card:ℚ) - (s:ℚ)/N*u

def Bad (P : Layout k N) (s d j : ℕ) (g : Keys N) : Prop :=
  ∃ i : Fin k, ∃ u : Fin (N+1), (d:ℚ)*(20+j) < |discrepancy P s (sample s g) i u.val|

def shift (s : ℕ) (T : Finset (Fin N)) (f : Fin N → ℚ) : ℚ :=
  (∑ z ∈ T, f z) - (s:ℚ)/N * ∑ z, f z

end LatinQuick
end
