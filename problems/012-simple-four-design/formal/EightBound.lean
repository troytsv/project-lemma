import EightBridge
namespace Design13.Links
theorem eight_bound (D : Finset (Finset (Fin 8))) (hb : ∀ B ∈ D, B.card = 6) (hn : D.card ≤ 6) :
    6 ≤ (((Finset.univ : Finset (Fin 8)).powersetCard 4).filter (fun Q => ∀ B ∈ D, ¬ Q ⊆ B)).card :=
  bound_of_check Mask.checked D hb hn
#print axioms eight_bound
end Design13.Links
