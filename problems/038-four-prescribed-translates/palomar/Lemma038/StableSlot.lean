module

public import Lemma038.StableRow
public import Lemma038.StableMultiplicity

@[expose] public section

/-! Coordinates for the recipient. The paying row y and its shift s are
translated independently. The displacements are a=p-s, b=q-s, c=d-s. -/
namespace AbelianFour.Stability
open AbelianTriple Finset
variable {G : Type*} [AddCommGroup G]

structure First (S : Finset G) (y a b c : G) : Prop where
  left : y+a ∈ S
  right : y+b ∈ S
  roof : y+a+a-c ∈ S
  absent : y+c ∉ S

structure Second (S : Finset G) (y a b c : G) : Prop where
  row : y+a-b ∈ S
  left : y+a+a-b ∈ S
  top : y+a+a+a-b-b ∈ S
  below : y+a-b-b ∈ S
  right : y+a-b+c ∈ S

structure Third (S : Finset G) (y a b c : G) : Prop where
  row : y+a-b ∈ S
  tail : y+a-b-c ∈ S
  left : y+a+a-b-b-c ∈ S
  top : y+a+a+a-b-b-c-c ∈ S
  right : y+a-c-c ∈ S
  absent : y+a-b-b ∉ S

/-- Charge slot p of the singleton with row y and shift s for row x. -/
def Pay (S T : Finset G) (y s p x : G) : Prop :=
  ∃ q d, Four T s p q d ∧
    ((x=y+(p-s) ∧ First S y (p-s) (q-s) (d-s)) ∨
     (Sole S T y p q ∧
      ((x=y+(p-s)-(q-s) ∧ Second S y (p-s) (q-s) (d-s)) ∨
       (x=y+(p-s)-(q-s)-(d-s) ∧ Third S y (p-s) (q-s) (d-s)))))

def Single (S T : Finset G) (y s : G) : Prop :=
  ∀ p ∈ T, s ≠ p → y+(s-p) ∉ S

/-- A triple is indexed by its physical sum. The missing shift i is
determined by that sum and just one occurrence can pass the last test. -/
def TriplePay (S T : Finset G) (z x : G) : Prop :=
  ∃ i d, i ∈ T ∧ d ∈ T ∧ z=x+d ∧ (∀ p ∈ T, z-p ∉ S ↔ p=i) ∧
    (∀ p ∈ T, z-p ∈ S → (z+i-p-p ∈ S ↔ p=d))

variable {S T : Finset G} {x y z s p q d w : G}

lemma Pay.mem (h : Pay S T y s p x) : p ∈ T ∧ s ≠ p := by
  obtain ⟨_,_,f,_⟩ := h
  exact ⟨f.hb,f.ab⟩

lemma Pay.same (a : Pay S T y s p x) (b : Pay S T y s p w) : x=w := by
  obtain ⟨i,j,f,A⟩ := a
  obtain ⟨k,l,h,B⟩ := b
  rcases A with ⟨e,u⟩|⟨v,u⟩
  · rcases B with ⟨e',_⟩|⟨v',_⟩
    · exact e.trans e'.symm
    · exact (h.ac (v'.2.2 s h.ha h.ab.symm u.left)).elim
  rcases B with ⟨_,u'⟩|⟨v',u'⟩
  · exact (f.ac (v.2.2 s f.ha f.ab.symm u'.left)).elim
  have ik := v'.2.2 i f.hc f.bc v.2.1
  subst k
  have jl : j=l := by
    rcases h.cases j f.hd with e|e|e|e
    · exact (f.ad e.symm).elim
    · exact (f.bd e.symm).elim
    · exact (f.cd e.symm).elim
    · exact e
  subst l
  rcases u with ⟨e,h1⟩ | ⟨e,h1⟩ <;> rcases u' with ⟨e',h2⟩|⟨e',h2⟩
  · exact e.trans e'.symm
  · exact (h2.absent h1.below).elim
  · exact (h1.absent h2.below).elim
  · exact e.trans e'.symm

lemma TriplePay.same (a : TriplePay S T z x) (b : TriplePay S T z w)
    (hx : x ∈ S) : x=w := by
  obtain ⟨i,d,hi,hd,e,h,k⟩ := a
  obtain ⟨j,f,_,_,v,h',k'⟩ := b
  have ij := (h' i hi).mp ((h i hi).mpr rfl)
  subst j
  have atD : z-d ∈ S := by rwa [e,add_sub_cancel_right]
  have df := (k' d hd atD).mp ((k d hd atD).mpr rfl)
  subst f
  exact add_right_cancel (e.symm.trans v)

end AbelianFour.Stability
