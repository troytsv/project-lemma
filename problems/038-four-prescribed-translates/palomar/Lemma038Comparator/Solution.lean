module

public import Lemma038.RecRecover

@[expose] public section

/-- Theorem 2. For nonempty S and four shifts, classify equality together with the two
progression conditions by squares, crosses and the occupied cosets. -/
theorem Lemma038Comparator.classification :
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
      S.Nonempty → T.card = 4 →
      (((∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = y+y → x = y ∧ y = z) ∧ (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z = y+y → x
        = y ∧ y = z) ∧ ((S ×ˢ T).image fun p => p.1+p.2).card = 2 * S.card) ↔
        ∃ t a b : G,
          T = {t, t+a, t+b, t+a+b} ∧
          (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a+a = 0 ∧ b+b+b = 0) ∧
          (let inside := fun v : G =>
             v = 0 ∨ (v = a ∨ v = -a ∨ v = b ∨ v = -b) ∨
             v = a+b ∨ v = a-b ∨ v = -a+b ∨ v = -a-b;
           (∀ x ∈ S, ∃ z : G,
             (x-z = a ∨ x-z = -a ∨ x-z = b ∨ x-z = -b) ∧
             ∀ y : G, inside (y-z) →
               (y ∈ S ↔ y-z = a ∨ y-z = -a ∨ y-z = b ∨ y-z = -b)) ∧
           (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, inside (x+z-(y+y)) →
             inside (x-y) ∧ inside (y-z)))) :=
  fun (G : Type) [grp : AddCommGroup G] [eqG : DecidableEq G] (S T : Finset G) =>
    @AbelianFour.physical_equality G grp eqG S T

/-- Theorem 3 and Section 6.1. With at least four shifts, test the shifts and filter the
original rows once to return the greatest equality subset. -/
theorem Lemma038Comparator.recovery :
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    4 ≤ T.card →
    let R :=
      (if decide (∃ t ∈ T, ∃ u ∈ T, ∃ v ∈ T,
        T = {t, t+(u-t), t+(v-t), t+(u-t)+(v-t)} ∧
        u-t ≠ 0 ∧ v-t ≠ 0 ∧ u-t ≠ v-t ∧ u-t ≠ -(v-t) ∧
        (u-t)+(u-t)+(u-t) = 0 ∧ (v-t)+(v-t)+(v-t) = 0) then
        (let ones := ((S ×ˢ T).image fun p => p.1 + p.2).filter fun z =>
            (T.filter fun j => z-j ∈ S).card = 1;
          S.filter fun x => ∀ i ∈ T, x+i ∉ ones)
      else ∅);
      R ⊆ S ∧ ((R ×ˢ T).image fun p => p.1+p.2).card = 2*R.card ∧
      (∀ U : Finset G, U ⊆ S → ((U ×ˢ T).image fun p => p.1+p.2).card = 2*U.card → U ⊆ R) ∧
      ∀ x : G, x ∈ R ↔ x ∈ S ∧ (∃ t a b : G, T = {t,t+a,t+b,t+a+b} ∧ (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧
        a+a+a=0 ∧ b+b+b=0)) ∧ ∀ i ∈ T, x+i ∉ (((S ×ˢ T).image fun p => p.1+p.2).filter fun z => ((S ×ˢ
        T).filter fun p => p.1+p.2=z).card = 1) :=
  fun (G : Type) [grp : AddCommGroup G] [eqG : DecidableEq G] (S T : Finset G) =>
    @AbelianFour.Stability.Recognition.recovery G grp eqG S T

/-- Proposition 10 and Section 6.1. For four shifts either strict test forces a square and a
nonempty greatest equality subset. At most one row is lost per unique sum. -/
theorem Lemma038Comparator.trigger :
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    T.card = 4 →
    (5*(((S ×ˢ T).image fun p => p.1+p.2).filter fun z => ((S ×ˢ T).filter fun p => p.1+p.2=z).card =
      1).card < S.card ∨ 20*(((S ×ˢ T).image fun p => p.1+p.2).card-2*S.card) < S.card) →
    let R :=
      (let ones := ((S ×ˢ T).image fun p => p.1 + p.2).filter fun z =>
          (T.filter fun j => z-j ∈ S).card = 1;
        S.filter fun x => ∀ i ∈ T, x+i ∉ ones);
      5*(((S ×ˢ T).image fun p => p.1+p.2).filter fun z => ((S ×ˢ T).filter fun p => p.1+p.2=z).card =
        1).card < S.card ∧ R.Nonempty ∧
      ∃ t a b : G, T = {t,t+a,t+b,t+a+b} ∧ (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a+a=0 ∧ b+b+b=0) ∧ R ⊆ S ∧
      S.card-R.card ≤ (((S ×ˢ T).image fun p => p.1+p.2).filter fun z => ((S ×ˢ T).filter fun p =>
        p.1+p.2=z).card = 1).card ∧
      ((R ×ˢ T).image fun p => p.1+p.2).card = 2*R.card ∧
      (∀ U : Finset G, U ⊆ S → ((U ×ˢ T).image fun p => p.1+p.2).card = 2*U.card → U ⊆ R) ∧
      (∀ x ∈ R, ∃ z : G, (x-z=a ∨ x-z= -a ∨ x-z=b ∨ x-z= -b) ∧
        ∀ y : G, (y-z=0 ∨ (y-z=a ∨ y-z= -a ∨ y-z=b ∨ y-z= -b) ∨ y-z=a+b ∨ y-z=a-b ∨ y-z= -a+b ∨ y-z= -a-b)
          → (y ∈ R ↔ (y-z=a ∨ y-z= -a ∨ y-z=b ∨ y-z= -b))) ∧
        (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R,
          (x+z-(y+y)=0 ∨ (x+z-(y+y)=a ∨ x+z-(y+y)= -a ∨ x+z-(y+y)=b ∨ x+z-(y+y)= -b) ∨ x+z-(y+y)=a+b ∨
            x+z-(y+y)=a-b ∨ x+z-(y+y)= -a+b ∨ x+z-(y+y)= -a-b) →
          (x-y=0 ∨ (x-y=a ∨ x-y= -a ∨ x-y=b ∨ x-y= -b) ∨ x-y=a+b ∨ x-y=a-b ∨ x-y= -a+b ∨ x-y= -a-b) ∧
            (y-z=0 ∨ (y-z=a ∨ y-z= -a ∨ y-z=b ∨ y-z= -b) ∨ y-z=a+b ∨ y-z=a-b ∨ y-z= -a+b ∨ y-z= -a-b)) :=
  fun (G : Type) [grp : AddCommGroup G] [eqG : DecidableEq G] (S T : Finset G) =>
    @AbelianFour.Stability.Recognition.trigger G grp eqG S T
