module

public import Families
public import ReadSix

@[expose] public section


namespace Weave
open Strip

private theorem distance {a b : P} (h : step a b = true) :
    ((a.1 : ℤ) - b.1)^2 + ((a.2 : ℤ) - b.2)^2 = 13 := by
  simp only [step,decide_eq_true_eq] at h
  have d (i j k : ℕ) (e : i+k=j ∨ j+k=i) : ((i : ℤ)-j)^2 = (k:ℤ)^2 := by
    rcases e with e|e
    · rw [show (i:ℤ)-j = -(k:ℤ) by omega,neg_sq]
    · rw [show (i:ℤ)-j = (k:ℤ) by omega]
  rcases h with ⟨x,y⟩|⟨x,y⟩ <;> rw [d _ _ _ x,d _ _ _ y] <;> decide

/-- With actual cells, common start, common last square and identical support.
The index function records the independent strip choices from left to right. -/
theorem many (n : ℕ) (hn : 20 ≤ n) :
    ∃ F : (Fin ((n-20)/12) → Fin 136) → List (ℕ × ℕ),
      Function.Injective F ∧
      (∀ u, (F u).length = (if n%4=2 then 6*n-4 else 6*n-3) ∧
        (F u).head? = some (1,0) ∧ (F u).Nodup ∧
        (∀ p ∈ F u, p.1 < 6 ∧ p.2 < n) ∧
        ∀ (i : ℕ) (hi : i+1 < (F u).length),
          (((F u)[i].1 : ℤ) - (F u)[i+1].1)^2 +
          (((F u)[i].2 : ℤ) - (F u)[i+1].2)^2 = 13) ∧
      (∀ u v, (F u).getLast? = (F v).getLast? ∧ ∀ p, p ∈ F u ↔ p ∈ F v) := by
  let b := 20 + (n-20)%12
  let q := (n-20)/12
  obtain ⟨xs,base,len⟩ := Caps.starter b (by unfold b; omega) (by unfold b; omega)
  obtain ⟨G,inj,valid,common⟩ := series base q
  have e : b+12*q = n := by unfold b q; omega
  have r : b%4 = n%4 := by omega
  refine ⟨fun x => (1,0) :: G x,fun u v h => inj u v (List.cons.inj h).2,?_,?_⟩
  · intro u
    obtain ⟨fits,size⟩ := valid u
    rw [e] at fits
    refine ⟨?_,rfl,fits.2.1,fits.1,fun i hi => distance (legal_at fits.2.2.1 i hi)⟩
    unfold Caps.target at len
    rw [r] at len
    rw [List.length_cons,size]
    split <;> split at len <;> omega
  · exact fun u v => ⟨(common u v).2,fun _ => (common u v).1.mem_iff⟩

#print axioms many
end Weave
