module

public import Deletion019.UniformPath

@[expose] public section

namespace Score27Path
open Finset Modular019

variable {S K : Type*} [CommRing S] [DecidableEq S] [Field K] [DecidableEq K]

/-- A necessary *exact* obstruction, independent of the coordinates. -/
structure ExactScores (A : Finset S) : Prop where
  card : A.card = 6
  free : ProgressionFree A
  score : (reflections A).card = 27
  erased : ∀ z ∈ A, (reflections (A.erase z)).card = 22

/-- This version works for every affine injection preserving reflection values. -/
theorem ExactScores.map {A : Finset S} (H : ExactScores A) (f : S → K)
    (inj : Function.Injective f) (comm : ∀ a b, f (2*a-b) = 2*f a-f b) :
    ExactScores (A.image f) := by
  have ct (B : Finset S) : (reflections (B.image f)).card = (reflections B).card := by
    have key : reflections (B.image f) = (reflections B).image f := by
      ext z
      rw [mem_reflections,mem_image]
      constructor
      · rintro ⟨a,ha,b,hb,rfl⟩
        obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
        exact ⟨_,mem_reflections.mpr ⟨s,hs,t,ht,rfl⟩,comm s t⟩
      · rintro ⟨v,hv,rfl⟩
        obtain ⟨s,hs,t,ht,rfl⟩ := mem_reflections.mp hv
        exact ⟨_,mem_image_of_mem _ hs,_,mem_image_of_mem _ ht,(comm s t).symm⟩
    rw [key,card_image_of_injective _ inj]
  constructor
  · rw [card_image_of_injective _ inj,H.card]
  · intro a ha b hb c hc he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
    have eq : s = 2*t-u := by apply inj; rw [comm]; linear_combination he
    exact congrArg f (H.free _ hs _ ht _ hu (by rw [eq]; ring))
  · rw [ct,H.score]
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    rw [← image_erase inj,ct,H.erased w hw]

def canonical (B : Finset K) (x y : K) : Prop :=
  B = {0,1,x,x+1,y,y+2} ∨ B = {0,1,x,x+2,y,y+2} ∨
  B = {0,1,x,x+2,y,y+4} ∨ B = {0,1,4,x,x+2,y}

def NormalWitness (φ : S →+* K) (A : Finset S) : Prop :=
  ∃ z t : S, ∃ x y : K, z ∈ A ∧ z+t ∈ A ∧ t ≠ 0 ∧ φ t ≠ 0 ∧
    let f := fun a => (φ a - φ z) / φ t
    Function.Injective f ∧ (∀ a b, f (2*a-b) = 2*f a-f b) ∧
    ExactScores (A.image f) ∧ canonical (A.image f) x y

theorem normalize (φ : S →+* K) (hinj : Function.Injective φ)
    (A : Finset S) (hc : A.card = 6) (hf : ProgressionFree A)
    (hs : (reflections A).card ≤ 27) (hd : ∀ z ∈ A, 22 ≤ (reflections (A.erase z)).card)
    (forms : FormA A ∨ FormB A ∨ FormC A ∨ FormD A) : NormalWitness φ A := by
  obtain ⟨h27,h22⟩ := Score27.physical_equality A hc hf hs hd
  have H : ExactScores A := ⟨hc,hf,h27,h22⟩
  have key (z t u v : S) (ht : t ≠ 0)
      (ha : A = {z,z+t,u,u+t,v,v+2*t} ∨ A = {z,z+t,u,u+2*t,v,v+2*t} ∨
        A = {z,z+t,u,u+2*t,v,v+4*t} ∨ A = {z,z+t,z+4*t,u,u+2*t,v}) : NormalWitness φ A := by
    have ht' : φ t ≠ 0 := fun h => ht (hinj (h.trans (map_zero φ).symm))
    let f := fun a => (φ a - φ z) / φ t
    have inj : Function.Injective f := by
      intro a b he
      exact hinj (sub_left_inj.mp ((div_left_inj₀ ht').mp he))
    have comm (a b : S) : f (2*a-b) = 2*f a-f b := by
      simp only [f,map_sub,map_mul,map_ofNat]
      ring
    have hmem : z ∈ A ∧ z+t ∈ A := by
      rcases ha with e|e|e|e <;> rw [e] <;> simp
    refine ⟨z,t,f u,f v,hmem.1,hmem.2,ht,ht',inj,comm,H.map f inj comm,?_⟩
    have h0 : f z = 0 := by simp [f]
    have h1 (a : S) : f (a+t) = f a+1 := by
      simp only [f,map_add]
      field_simp
      ring
    have h2 (a : S) : f (a+2*t) = f a+2 := by
      simp only [f,map_add,map_mul,map_ofNat]
      field_simp
      ring
    have h4 (a : S) : f (a+4*t) = f a+4 := by
      simp only [f,map_add,map_mul,map_ofNat]
      field_simp
      ring
    change canonical (A.image f) (f u) (f v)
    rcases ha with e|e|e|e <;> rw [e] <;>
      simp only [canonical,image_insert,image_singleton,h0,h1,h2,h4,zero_add] <;> tauto
  rcases forms with ⟨z,t,u,v,ht,h⟩|⟨z,t,u,v,ht,h⟩|⟨z,t,u,v,ht,h⟩|⟨z,t,u,v,ht,h⟩
  · exact key z t u v ht (.inl h)
  · exact key z t u v ht (.inr (.inl h))
  · exact key z t u v ht (.inr (.inr (.inl h)))
  · exact key z t u v ht (.inr (.inr (.inr h)))

theorem prime_normal (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p))
    (hc : A.card = 6) (hf : ProgressionFree A) (hs : (reflections A).card ≤ 27)
    (hd : ∀ z ∈ A, 22 ≤ (reflections (A.erase z)).card) :
    29 ≤ p ∧ NormalWitness (RingHom.id (ZMod p)) A := by
  obtain ⟨hp,forms,_⟩ := prime_four p A hc hf hs hd
  exact ⟨hp,normalize _ Function.injective_id A hc hf hs hd forms⟩

theorem integer_normal (A : Finset ℤ)
    (hc : A.card = 6) (hf : ProgressionFree A) (hs : (reflections A).card ≤ 27)
    (hd : ∀ z ∈ A, 22 ≤ (reflections (A.erase z)).card) :
    NormalWitness (Int.castRingHom ℚ) A :=
  normalize _ Int.cast_injective A hc hf hs hd (integer_four A hc hf hs hd).1

#print axioms ExactScores.map
#print axioms normalize
#print axioms prime_normal
#print axioms integer_normal
end Score27Path
