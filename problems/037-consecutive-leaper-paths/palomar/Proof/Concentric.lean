module

public import Proof.Lozenge
public import Proof.ClipS

@[expose] public section

namespace Thin.Gem
open ThinWrap Peel

-- For a single path one can rotate the reversed square path, without
-- imposing any parity condition on the radius.
theorem round_any (r : Int) (hr : 1 ≤ r) :
    Rope (site r) (0,1) (1,2*r) := by
  have square : Rope (site r) (0,1) (2*r-1,0) := by
    refine (sFull r hr).same ?_ rfl rfl
    intro p
    simp only [site]
    omega
  have rotated : Rope (site r) (0,2*r-(2*r-1)) (1,2*r-0) := by
    refine square.reverse.transform (fun p => (p.2,2*r-p.1)) (fun p => (2*r-p.2,p.1))
      ?_ ?_ ?_ ?_
    · intro p
      apply Prod.ext <;> dsimp only <;> first | rfl | omega
    · intro p
      apply Prod.ext <;> dsimp only <;> first | rfl | omega
    · intro p
      simp only [site]
      omega
    · intro p q e
      simp only [diag] at e ⊢
      omega
  exact rotated.same (fun _ => Iff.rfl)
    (by apply Prod.ext <;> omega) (by apply Prod.ext <;> omega)

theorem round_one (r : Int) (hr : 1 ≤ r) (ho : r%2=1) :
    Rope (site r) (0,1) (1,2*r) := by
  have _ := ho
  exact round_any r hr

-- With four selected ports each outer port leads to its predecessor on
-- the inner boundary. Rotate the inner paths backwards by one quarter.
private def innerMap (r : Int) (p : V) : V := (2*r-2-p.2,p.1+2)
private def outerMap (r : Int) (p : V) : V := (p.2-2,2*r-2-p.1)

private theorem enter (r : Int) {A : V → Prop} {s t : V} (D : Rope A s t) :
    Rope (fun p => A (outerMap r p)) (innerMap r s) (innerMap r t) := by
  have gf (p : V) : outerMap r (innerMap r p) = p := by
    apply Prod.ext <;> simp only [outerMap,innerMap] <;> omega
  refine D.transform (innerMap r) (outerMap r) gf ?_ ?_ ?_
  · intro p
    apply Prod.ext <;> simp only [outerMap,innerMap] <;> omega
  · intro p
    change A p ↔ A (outerMap r (innerMap r p))
    rw [gf]
  · intro p q e
    simp only [diag,innerMap] at e ⊢
    omega

private def frontRim (r : Int) (p : V) :=
  tall 0 0 (2*r-2) p ∨ flat 0 2 (2*r) p

private def backRim (r : Int) (p : V) :=
  tall (2*r-1) 2 (2*r) p ∨ flat (2*r-1) 0 (2*r-2) p

private theorem frontPath (r : Int) (hr : 3 ≤ r) (A : V → Prop)
    (fits : ∀ p, A p → site (r-2) (outerMap r p))
    (D : Rope A (2*r-3,2) (2,3)) :
    Rope (fun p => frontRim r p ∨ A p) (0,1) (1,2*r) := by
  have left : Rope (tall 0 0 (2*r-2)) (0,1) (2*r-2,1) := by
    apply tallRun <;> simp only [tall] <;> omega
  have upper : Rope (flat 0 2 (2*r)) (1,2) (1,2*r) := by
    apply flatRun <;> simp only [flat] <;> omega
  have firstArc := left.join D (by
    intro p hp hq
    have e := fits p hq
    simp only [tall,site,outerMap] at hp e
    omega) ⟨Or.inr (by omega),Or.inl (by omega)⟩
  have joined := firstArc.join upper (by
    intro p hp hq
    have e := hp.imp id (fits p)
    simp only [tall,flat,site,outerMap] at e hq
    omega) ⟨Or.inr (by omega),Or.inr (by omega)⟩
  refine joined.same ?_ rfl rfl
  intro p
  simp only [frontRim,or_left_comm,or_comm]

private theorem backPath (r : Int) (hr : 3 ≤ r) (A : V → Prop)
    (fits : ∀ p, A p → site (r-2) (outerMap r p))
    (D : Rope A (3,2*r-2) (2*r-2,2*r-3)) :
    Rope (fun p => backRim r p ∨ A p) (2*r,2*r-1) (2*r-1,0) := by
  have right : Rope (tall (2*r-1) 2 (2*r)) (2,2*r-1) (2*r,2*r-1) := by
    apply tallRun <;> simp only [tall] <;> omega
  have lower : Rope (flat (2*r-1) 0 (2*r-2)) (2*r-1,0) (2*r-1,2*r-2) := by
    apply flatRun <;> simp only [flat] <;> omega
  have firstArc := right.reverse.join D (by
    intro p hp hq
    have e := fits p hq
    simp only [tall,site,outerMap] at hp e
    omega) ⟨Or.inl (by omega),Or.inr (by omega)⟩
  have joined := firstArc.join lower.reverse (by
    intro p hp hq
    have e := hp.imp id (fits p)
    simp only [tall,flat,site,outerMap] at e hq
    omega) ⟨Or.inl (by omega),Or.inl (by omega)⟩
  refine joined.same ?_ rfl rfl
  intro p
  simp only [backRim,or_left_comm,or_comm]

theorem round_two (r : Int) (hr : 1 ≤ r) (ho : r%2=1) :
    ∃ U W : V → Prop, Rope U (0,1) (1,2*r) ∧ Rope W (2*r,2*r-1) (2*r-1,0) ∧
      (∀ p, site r p ↔ U p ∨ W p) ∧ (∀ p, U p → W p → False) := by
  by_cases base : r=1
  · subst r
    have a : Rope (flat 0 1 2) (0,1) (1,2) := by
      apply flatRun <;> simp [flat]
    have b : Rope (flat 1 0 1) (1,0) (2,1) := by
      apply flatRun <;> simp [flat]
    refine ⟨_,_,a,b.reverse,?_,?_⟩
    · intro p
      simp only [site,flat]
      omega
    · intro p hp hq
      simp only [flat] at hp hq
      omega
  obtain ⟨U,W,a,b,cover,apart⟩ := round_two (r-2) (by omega) (by omega)
  have a' : Rope (fun p => U (outerMap r p)) (2*r-3,2) (2,3) := by
    refine (enter r a).same (fun _ => Iff.rfl) ?_ ?_
    · apply Prod.ext <;> simp only [innerMap] <;> omega
    · apply Prod.ext <;> simp only [innerMap] <;> omega
  have b' : Rope (fun p => W (outerMap r p)) (3,2*r-2) (2*r-2,2*r-3) := by
    refine (enter r b).same (fun _ => Iff.rfl) ?_ ?_
    · apply Prod.ext <;> simp only [innerMap] <;> omega
    · apply Prod.ext <;> simp only [innerMap] <;> omega
  have firstPath := frontPath r (by omega) _ (fun _ hp => (cover _).mpr (.inl hp)) a'
  have lastPath := backPath r (by omega) _ (fun _ hp => (cover _).mpr (.inr hp)) b'
  refine ⟨_,_,firstPath,lastPath,?_,?_⟩
  · intro p
    have splitRim : site r p ↔ frontRim r p ∨ backRim r p ∨ site (r-2) (outerMap r p) := by
      simp only [site,frontRim,backRim,tall,flat,outerMap]
      omega
    rw [splitRim,cover]
    simp only [or_left_comm,or_comm]
  · intro p hp hq
    have miss : (frontRim r p ∨ backRim r p) → site (r-2) (outerMap r p) → False := by
      simp only [frontRim,backRim,tall,flat,site,outerMap]
      omega
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · simp only [frontRim,backRim,tall,flat] at hp hq
      omega
    · exact miss (.inl hp) ((cover _).mpr (.inr hq))
    · exact miss (.inr hq) ((cover _).mpr (.inl hp))
    · exact apart _ hp hq
termination_by r.toNat
decreasing_by omega

end Thin.Gem
