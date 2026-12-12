import OriginalRule47
import Exposed47
import NoVoid47

open Finset
namespace Stars15.Envelope
open Stars15.Inverse

/-- The reduced support contains nine pairwise linear fours.
Together with the original support theorem this keeps all the
four-types used by the unreduced cover under control. -/
theorem sparse_rule : SparseRule := by
  intro s w meet pos cap mass size tight
  let z : Wide := ⟨93/4,le_rfl,by norm_num,s,w,meet,fun p hp => (pos p hp).le,
    by norm_num; exact mass,cap⟩
  by_contra avoid
  have h := z.core47 rfl size tight avoid
  obtain ⟨q,hq,empty⟩ := z.exposed47 h
  exact z.no_void47 h q hq empty

/-- The exact fifteen-block maximum for every integer capacity from 27 onward. -/
theorem maximum47 (k : ℕ) (hk : 27 ≤ k) :
    IsGreatest {v : ℕ | ∃ B : Fin 15 → Finset (Fin v), (∀ i, (B i).card ≤ k) ∧
      ∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} (target k) :=
  maximum_if original_rule sparse_rule k hk

#print axioms Stars15.Envelope.sparse_rule
#print axioms Stars15.Envelope.maximum47
end Stars15.Envelope
