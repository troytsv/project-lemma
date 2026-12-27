module

public import Lemma034.WarpTable

@[expose] public section

/- Read the gap word from left to right starting at index zero.
   Beyond its end every integer is present. -/
namespace Chomp.Loom
open Numbers Actual

theorem gap_reduction (K : Chain.Arena) (m : Nat)
    (even : m%2=0) (wide : 80*unitSize K.n K.m≤m) :
    let w := tableOf K m
    let S := decodeTable w
    Numerical S m ∧ w.length=m+54*unitSize K.n K.m ∧
    m<w.length ∧ w.length<2*m ∧ ¬S (w.length-1) ∧ (∀ y, w.length≤y → S y) ∧
    ((∃ x, starts S x) ↔ K.kayles K.n (fun i => i<K.n)) ∧
    (starts S m ↔ K.kayles K.n (fun i => i<K.n)) := by
  have pos := parametric K
  rw [← exactStep] at wide
  dsimp only
  rw [recovered K m even wide,width_exact,← exactStep]
  obtain ⟨a,b,c,d,e,f⟩ := all_even K m even wide
  exact ⟨a,rfl,by omega,b,c,d,e,f⟩

theorem number_chomp (K : Chain.Arena) :
    let w := instanceOf K
    let S := decodeTable w
    let m := 80*unitSize K.n K.m
    Numerical S m ∧ m%2=0 ∧ w.length=134*unitSize K.n K.m ∧
    w.length≤134*polynomial K.n K.m ∧
    m<w.length ∧ w.length<2*m ∧ ¬S (w.length-1) ∧ (∀ y, w.length≤y → S y) ∧
    ((∃ x, starts S x) ↔ K.kayles K.n (fun i => i<K.n)) ∧
    (starts S m ↔ K.kayles K.n (fun i => i<K.n)) := by
  have even : 80*unitSize K.n K.m%2=0 := by omega
  have h := gap_reduction K _ even (Nat.le_refl _)
  exact ⟨h.1,even,(table_size K).1,(table_size K).2,h.2.2⟩

end Chomp.Loom
