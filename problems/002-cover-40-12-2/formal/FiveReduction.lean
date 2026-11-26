import FiveResidual
import FiveOrbitTransport
import MarkedFive
import FiveParity
import RelabelCover

namespace CoverForty.FiveOrbit
open Finset Incidence

def evenRep : Line → Nat := ![15,113,402,676,840]
def eightReps : List (Line → Nat) := representatives.erase evenRep

theorem eightReps_length : eightReps.length = 8 := by decide +kernel

theorem even_rep_impossible : ¬ normalized evenRep := by
  rintro ⟨B,cap,cov,slots,rows⟩
  let idx : Line → Fin 7 := fun i => i.castLE (by decide)
  have fi : ∀ i, fixedLine (idx i) = i := by decide +kernel
  have mark (j : Line) : row B (slots (idx j)) = decode evenRep j := by rw [rows,fi]
  have four : ∀ j, (decode evenRep j).card = 4 := by decide +kernel
  have par : ∀ i : Block, 2 ∣ (univ.filter (fun j : Line => i ∈ decode evenRep j)).card := by
    decide +kernel
  exact no_even_five_rows cap cov (fun i => slots (idx i))
    (fun j => by simp [rank,mark,four]) (by simpa only [mark] using par)

private theorem normalized_of_marked {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {d : ℕ} (two : 2 ≤ d) (f : MarkedLowFamily B 5 d) :
    ∃ R ∈ representatives, normalized R := by
  classical
  obtain ⟨σ,hs,R,hR,τ,align⟩ := five_lines_normalize (fun i => row B (f.p i)) f.rank_four f.linear
  let D := relabel B τ
  let g (i : Line) := f.p (σ.symm i)
  have gr (i : Line) : row D (g i) = decode R i := by
    rw [relabel_row]
    simpa [g] using align (σ.symm i)
  have initial (i : Line) (hi : i.val < 2) : (σ.symm i).val < d := by
    have := (markedPermutations_marked σ hs (σ.symm i)).1 (by simpa using hi)
    omega
  obtain ⟨u,une,ur⟩ := f.twin (σ.symm 0) (initial 0 (by decide))
  obtain ⟨v,vne,vr⟩ := f.twin (σ.symm 1) (initial 1 (by decide))
  let pick : Fin 7 → Point := ![g 0,g 1,g 2,g 3,g 4,u,v]
  have ru : row D u = decode R 0 := by rw [relabel_row,ur]; exact (relabel_row _ _ _).symm.trans (gr 0)
  have rv : row D v = decode R 1 := by rw [relabel_row,vr]; exact (relabel_row _ _ _).symm.trans (gr 1)
  have pr (a : Fin 7) : row D (pick a) = decode R (fixedLine a) := by
    fin_cases a <;> simp [pick,fixedLine,gr,ru,rv]
  have uniq : Function.Injective (decode R) := by
    intro i j same
    by_contra diff
    obtain ⟨size,lin⟩ := representatives_valid R hR
    have h := lin i j diff
    rw [same,inter_self,size] at h
    contradiction
  have combine (a b : Fin 7) (h : fixedLine a = fixedLine b) :
      a = b ∨ (a=0 ∧ b=5) ∨ (a=5 ∧ b=0) ∨ (a=1 ∧ b=6) ∨ (a=6 ∧ b=1) := by
    revert a b
    decide +kernel
  have inj : Function.Injective pick := by
    intro a b same
    have eq := uniq ((pr a).symm.trans ((congrArg (row D) same).trans (pr b)))
    rcases combine a b eq with ok | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ok
    · exact (une same.symm).elim
    · exact (une same).elim
    · exact (vne same.symm).elim
    · exact (vne same).elim
  exact ⟨R,hR,D,(fun i => (full (τ.symm i)).le),relabel_cov cov τ,⟨pick,inj⟩,pr⟩

/-- An exact reduction for unrestricted fifteen-block feasibility. Each of the
eight residual problems has 33 points, known coordinate capacities and five
prescribed rows every residual point must hit. -/
theorem feasible_iff_eight_residuals : Feasible 40 12 15 ↔ ∃ R ∈ eightReps, Residual R := by
  classical
  constructor
  · intro feas
    obtain ⟨B,full,cov,_⟩ := feasible_iff_with_double.mp feas
    obtain ⟨f⟩ := universal_five_mark full cov
    have two := at_least_two_doubles full cov
    obtain ⟨R,hR,realizes⟩ := normalized_of_marked full cov (by omega) f
    have ne : R ≠ evenRep := fun eq => even_rep_impossible (eq ▸ realizes)
    exact ⟨R,(List.mem_erase_of_ne ne).mpr hR,(normalized_iff_residual R hR).mp realizes⟩
  · rintro ⟨R,hR,res⟩
    have inAll : R ∈ representatives := List.mem_of_mem_erase hR
    obtain ⟨B,cap,cov,_⟩ := (normalized_iff_residual R inAll).mpr res
    exact ⟨B,cap,cov⟩

#print axioms feasible_iff_eight_residuals
end CoverForty.FiveOrbit
