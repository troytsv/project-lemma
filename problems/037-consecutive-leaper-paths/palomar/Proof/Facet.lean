module

public import Proof.Lozenge
public import Proof.OddBlock

@[expose] public section

namespace Thin.Gem
open ThinWrap Peel

private def stroke (d l h : Int) (p : V) :=
  l ≤ p.1 ∧ p.1 ≤ h ∧ p.2 = p.1+d

private theorem straight (d l h : Int) (ok : l ≤ h) :
    Rope (stroke d l h) (l,l+d) (h,h+d) := by
  refine sweep _ l h Prod.fst (fun i => (i,i+d)) ok ?_ ?_ ?_
  · intro i low high
    exact ⟨⟨low,high,rfl⟩,rfl⟩
  · intro p hp
    exact ⟨hp.1,hp.2.1,Prod.ext rfl hp.2.2⟩
  intro i _ _
  exact ⟨.inl rfl,.inl (by omega)⟩

-- Leave the initial site of the longer row free for the band insertion.
private def tailRows (d k : Int) (p : V) :=
  stroke d 1 k p ∨ stroke (d+2) 0 (k-2) p

private theorem ladder (d k : Int) (lo : 1 ≤ k) (odd : k%2=1) :
    Rope (tailRows d k) (1,1+d) (k,k+d) := by
  by_cases one : k=1
  · subst k
    refine (point (1,1+d)).same ?_ rfl rfl
    rintro ⟨i,j⟩
    simp only [Prod.mk.injEq,tailRows,stroke]
    omega
  have old := ladder d (k-2) (by omega) (by omega)
  have short := old.join (straight (d+2) (k-3) (k-2) (by omega)) (by
    intro p
    simp only [tailRows,stroke]
    omega) ⟨.inr (by omega),.inl (by omega)⟩
  have both := short.join (straight d (k-1) k (by omega)) (by
    intro p
    simp only [tailRows,stroke]
    omega) ⟨.inl (by omega),.inr (by omega)⟩
  refine both.same ?_ rfl rfl
  intro p
  simp only [tailRows,stroke]
  omega
termination_by k.toNat
decreasing_by omega

private theorem afterTop {r t : Int} (h : 0 ≤ t) (e : t < r) :
    Rope (fun p => facet r t p ∧ p ≠ top t) (1,2*t+2) (far r t) := by
  have path := ladder (2*t+1) (2*r-2*t-1) (by omega) (by omega)
  refine path.same ?_ ?_ ?_
  · rintro ⟨i,j⟩
    simp only [tailRows,stroke,facet,site,top,ne_eq,Prod.mk.injEq]
    omega
  · apply Prod.ext <;> omega
  unfold far
  apply Prod.ext <;> omega

/-- The two parallel rows retain the endpoints of the longer one.
    At t = r-1 the shorter row is empty. -/
theorem rail {r t : Int} (h : 0 ≤ t) (e : t < r) :
    Rope (facet r t) (top t) (far r t) := by
  have allRows := (point (top t)).join (afterTop h e)
    (fun _ a b => b.2 a) ⟨.inl rfl,.inl (by dsimp only [top]; omega)⟩
  refine allRows.same ?_ rfl rfl
  intro p
  constructor
  · rintro (rfl|q)
    · simp only [facet,site,top]
      omega
    exact q.1
  intro q
  by_cases a : p = top t
  · exact .inl a
  exact .inr ⟨q,a⟩

-- Break the central ladder between the sites (1,2) and (2,3).
-- Go back to (0,1), along the transpose, then back to (2,3).
private theorem bandPath {r : Int} (hr : 3 ≤ r) :
    Rope (band r) (1,2) (2,3) := by
  have first := (straight 1 0 1 (by decide)).reverse.join
    (straight (-1) 1 (2*r) (by omega)) (by
      intro p
      simp only [stroke]
      omega) ⟨.inl rfl,.inr rfl⟩
  have both := first.join (straight 1 2 (2*r-1) (by omega)).reverse (by
    intro p
    simp only [stroke]
    omega) ⟨.inr (by omega),.inl (by omega)⟩
  refine both.same ?_ rfl rfl
  intro p
  simp only [band,site,stroke]
  omega

/-- Absorb the two central rows by replacing the first step of rail 1. -/
theorem rail_insert {r : Int} (hr : 3 ≤ r) :
    Rope (fun p => facet r 1 p ∨ band r p) (top 1) (far r 1) := by
  have head := (point (top 1)).join (bandPath hr) (by
    rintro p rfl b
    simp only [band,top] at b
    omega) ⟨.inl rfl,.inr rfl⟩
  have path := head.join (afterTop (t:=1) (r:=r) (by decide) (by omega)) (by
    rintro p (eq|b) f
    · exact f.2 eq
    have a := f.1
    simp only [band,facet] at b a
    omega) ⟨.inr rfl,.inl rfl⟩
  refine path.same ?_ rfl rfl
  intro p
  constructor
  · rintro ((rfl|b)|f)
    · left
      simp only [facet,site,top]
      omega
    · exact .inr b
    exact .inl f.1
  rintro (f|b)
  · by_cases eq : p = top 1
    · exact .inl (.inl eq)
    exact .inr ⟨f,eq⟩
  exact .inl (.inr b)

end Thin.Gem
