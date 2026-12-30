import CCContacts
namespace CriticalJoin.Restrict.Common
open Finset
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable (I : Finset ι) (F : ι → Finset α)

def Triple (W U : Finset α) : Prop :=
  U.card = 3 ∧ ∃ i ∈ I, F i ∩ W = U

def EndSide (W C : Finset α) : Prop :=
  C.card ≠ 2 ∧
  ∃ U, Triple I F W U ∧ Side I F (W \ U) C ∧
  ∃ z ∈ U, ∀ i ∈ active I F C, (F i ∩ W).card = 3 →
    (∃ x ∈ C, F i ∩ W = insert x (U.erase z)) ∧
    ¬ Contact I F ((W \ U) \ C) z

def Target (W : Finset α) : Prop :=
  Covered I F W → Critical I F W → Unsplit I F W →
  (∃ T, Triple I F W T) →
  (∀ U, Triple I F W U →
     Critical I F (W \ U) ∧ ¬ Unsplit I F (W \ U)) →
  ∃ C D, Separated I F C D ∧ EndSide I F W C ∧ EndSide I F W D

end CriticalJoin.Restrict.Common
