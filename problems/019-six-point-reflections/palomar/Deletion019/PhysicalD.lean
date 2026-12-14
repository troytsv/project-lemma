module

public import Deletion019.DTable

@[expose] public section

namespace PilotD
open Finset Modular019 Score27Path SharedD
open Score27Pilot.E (evalK)
variable {K S : Type} [Field K] [DecidableEq K] [CommRing S] [DecidableEq S]

theorem chart_eq (x y : K) : chart K T x y = {0,1,4,x,x+2,y} := by
  unfold chart
  rw [show range 6 = ({0,1,2,3,4,5} : Finset ℕ) from by decide]
  norm_num [image_insert,T,evalK]

theorem excludes_D (p : ℕ) [CharP K p] (hp : p=0 ∨ p.Prime ∧ 29 ≤ p)
    (x y : K) : ¬ ExactScores ({0,1,4,x,x+2,y} : Finset K) := by
  rw [← chart_eq]
  exact exclude_chart p hp validD verified.1 verified.2.1 verified.2.2 x y

theorem normalized (p : ℕ) [CharP K p] (hp : p=0 ∨ p.Prime ∧ 29 ≤ p)
    (x y : K) (B : Finset K) (he : B = {0,1,4,x,x+2,y}) (hc : B.card = 6)
    (hf : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a+c = 2*b → a=b)
    (hs : ((B ×ˢ B).image (fun q => 2*q.1-q.2)).card ≤ 27) :
    ∃ z ∈ B, (((B.erase z) ×ˢ (B.erase z)).image (fun q => 2*q.1-q.2)).card ≤ 21 := by
  by_contra! hd
  subst B
  obtain ⟨h27,h22⟩ := Score27.physical_equality _ hc hf hs hd
  exact excludes_D p hp x y ⟨hc,hf,h27,h22⟩

theorem relabel (φ : S →+* K) (hinj : Function.Injective φ)
    (p : ℕ) [CharP K p] (hp : p=0 ∨ p.Prime ∧ 29 ≤ p)
    (A : Finset S) (a d u w : S) (ha : A = {a,a+d,a+4*d,u,u+2*d,w})
    (hc : A.card = 6) (hf : ProgressionFree A) (hs : (reflections A).card ≤ 27) :
    ∃ z ∈ A, (reflections (A.erase z)).card ≤ 21 := by
  have hd : d ≠ 0 := by
    intro h
    have sub : A ⊆ insert a (insert u {w}) := by
      rw [ha,h]
      simp
    have le := card_le_card sub
    have bu := card_insert_le a (insert u {w})
    have bw := card_insert_le u {w}
    rw [card_singleton] at bw
    omega
  have hd' : φ d ≠ 0 := fun h => hd (hinj (h.trans (map_zero φ).symm))
  let f := fun z => (φ z - φ a)/φ d
  have inj : Function.Injective f := by
    intro v z he
    exact hinj (sub_left_inj.mp ((div_left_inj₀ hd').mp he))
  have comm (s t : S) : f (2*s-t) = 2*f s - f t := by
    simp only [f,map_sub,map_mul,map_ofNat]
    ring
  have img : A.image f = {0,1,4,f u,f u+2,f w} := by
    have h₀ : f a = 0 := by simp [f]
    have h₁ : f (a+d) = 1 := by simp [f,hd']
    have h₄ : f (a+4*d) = 4 := by
      simp only [f,map_add,map_mul,map_ofNat]
      field_simp
      ring
    have h₂ : f (u+2*d) = f u+2 := by
      simp only [f,map_add,map_mul,map_ofNat]
      field_simp
      ring
    rw [ha]
    simp only [image_insert,image_singleton,h₀,h₁,h₄,h₂]
  by_contra! hn
  obtain ⟨h27,h22⟩ := Score27.physical_equality _ hc hf hs hn
  have H : ExactScores A := ⟨hc,hf,h27,h22⟩
  have map := H.map f inj comm
  rw [img] at map
  exact excludes_D p hp _ _ map

theorem prime_chartD (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (a d u w : ZMod p)
    (ha : A = {a,a+d,a+4*d,u,u+2*d,w}) (hc : A.card = 6)
    (hf : ∀ r ∈ A, ∀ s ∈ A, ∀ t ∈ A, r+t=2*s → r=s)
    (hs : ((A ×ˢ A).image (fun q => 2*q.1-q.2)).card ≤ 27) :
    ∃ z ∈ A, (((A.erase z) ×ˢ (A.erase z)).image (fun q => 2*q.1-q.2)).card ≤ 21 := by
  by_cases h : p < 29
  · exact Score27Pilot.small_prime p h _ hc hf hs
  · exact relabel (RingHom.id (ZMod p)) Function.injective_id p (.inr ⟨Fact.out,by omega⟩)
      A a d u w ha hc hf hs

theorem integer_chartD (A : Finset ℤ) (a d u w : ℤ)
    (ha : A = {a,a+d,a+4*d,u,u+2*d,w}) (hc : A.card = 6)
    (hf : ∀ r ∈ A, ∀ s ∈ A, ∀ t ∈ A, r+t=2*s → r=s)
    (hs : ((A ×ˢ A).image (fun q => 2*q.1-q.2)).card ≤ 27) :
    ∃ z ∈ A, (((A.erase z) ×ˢ (A.erase z)).image (fun q => 2*q.1-q.2)).card ≤ 21 :=
  relabel (Int.castRingHom ℚ) Int.cast_injective 0 (.inl rfl) A a d u w ha hc hf hs

#print axioms excludes_D
#print axioms normalized
#print axioms prime_chartD
#print axioms integer_chartD
end PilotD
