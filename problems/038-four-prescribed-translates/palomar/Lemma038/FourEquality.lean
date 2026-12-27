module

public import Lemma038.FourForward
public import Lemma038.FourFibres
public import Lemma038.FourQuotient

@[expose] public section

/-! Exact equality for four prescribed translates. No hypothesis on the
    ambient order. The no-progression condition includes repeated endpoints. -/
namespace AbelianFour
open AbelianTriple Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- All four-shift equality cases. Neither input is assumed free on the right. -/
theorem equality (S T : Finset G) (ne : S.Nonempty) :
    (Free S ∧ Free T ∧ T.card = 4 ∧ (sums S T).card = 2*S.card) ↔ Shape S T := by
  constructor
  · rintro ⟨ap,ft,n,h⟩
    obtain ⟨t,a,b,sq,pl,cr⟩ := forward ap ft ne n h
    exact ⟨t,a,b,sq,pl,cr,(quotient_iff pl cr).mp ap⟩
  · rintro ⟨t,a,b,rfl,pl,cr,qf⟩
    exact converse t pl cr qf

/-- All equality cases can be obtained by choosing one center per occupied coset. -/
theorem parametrization (S T : Finset G) :
    (S.Nonempty ∧ Free S ∧ Free T ∧ T.card = 4 ∧ (sums S T).card = 2*S.card) ↔
    ∃ (t a b : G) (Z : Finset G), T = square t a b ∧ Plane a b ∧ Z.Nonempty ∧
      CentersDistinct Z a b ∧ Free (occupiedCosets Z a b) ∧ S = crossesAt Z a b := by
  classical
  constructor
  · rintro ⟨ne,h⟩
    obtain ⟨t,a,b,sq,pl,cr,qf⟩ := (equality S T ne).mp h
    obtain ⟨Z,hd,rfl⟩ := representatives pl cr
    have q := (centers_quotient Z pl).mp qf
    have hn := card_pos.mpr ne
    rw [crosses_card Z pl hd] at hn
    exact ⟨t,a,b,Z,sq,pl,card_pos.mp (by omega),hd,
      (quotient_image Z _ (mem_generated pl)).mp q,rfl⟩
  · rintro ⟨t,a,b,Z,rfl,pl,ne,hd,q,rfl⟩
    have qf : QuotFree Z a b := (quotient_image Z _ (mem_generated pl)).mpr q
    obtain ⟨cr,free⟩ := arbitrary_centers Z pl hd qf
    have ne' : (crossesAt Z a b).Nonempty := by
      rw [← card_pos,crosses_card Z pl hd]
      have := card_pos.mpr ne
      omega
    exact ⟨ne',converse t pl cr free⟩

/-- Two representations as actual ordered pairs, without a choice of labeling. -/
theorem pair_count (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4)
    (h : (sums S T).card = 2*S.card) :
    ∀ z ∈ sums S T, ((S ×ˢ T).filter fun p => p.1+p.2 = z).card = 2 := by
  intro z hz
  exact (col_card S T z).symm.trans (twice ap ft n h hz)

/-- An unpacked version for checking all axis conditions independently. -/
def Axes (a b : G) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a+a = 0 ∧ b+b+b = 0

omit [DecidableEq G] in
theorem axes {a b : G} : Plane a b ↔ Axes a b := by
  exact ⟨fun p => ⟨p.a0,p.b0,p.ab,p.anb,p.a3,p.b3⟩,
    fun ⟨i,j,k,l,m,n⟩ => ⟨i,j,k,l,m,n⟩⟩

theorem physical_equality (S T : Finset G) (ne : S.Nonempty) (n : T.card = 4) :
    (Free S ∧ Free T ∧ (sums S T).card = 2*S.card) ↔
    ∃ t a b : G, T = square t a b ∧ Axes a b ∧ Crosses S a b ∧ QuotFree S a b := by
  simpa only [Shape,axes,n,true_and] using equality S T ne

theorem construction (Z : Finset G) (t a b : G) (_ne : Z.Nonempty)
    (ax : Axes a b) (hd : CentersDistinct Z a b) (qf : QuotFree Z a b) :
    let S := crossesAt Z a b
    let T := square t a b
    Free S ∧ Free T ∧ T.card = 4 ∧ S.card = 4*Z.card ∧ (sums S T).card = 2*S.card := by
  have pl := axes.mpr ax
  obtain ⟨cr,q⟩ := arbitrary_centers Z pl hd qf
  obtain ⟨ap,ft,n,h⟩ := converse t pl cr q
  exact ⟨ap,ft,n,crosses_card Z pl hd,h⟩

end AbelianFour
