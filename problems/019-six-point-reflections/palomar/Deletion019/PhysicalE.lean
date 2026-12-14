module

public import Deletion019.Membership

@[expose] public section

namespace Score27Pilot.E
open Finset Modular019
variable {S K : Type} [CommRing S] [DecidableEq S] [Field K] [DecidableEq K]

/-- Transport a putative counterexample along any injection preserving reflections. -/
theorem transport {A : Finset S} (f : S → K) (inj : Function.Injective f)
    (comm : ∀ a b, f (2*a-b) = 2*f a-f b)
    (hc : A.card = 6) (hf : ProgressionFree A) (hs : (reflections A).card ≤ 27)
    (hd : ∀ z ∈ A, 22 ≤ (reflections (A.erase z)).card) {x y : K}
    (he : A.image f = shape x y) : Saturated x y := by
  have ct (B : Finset S) : (reflections (B.image f)).card = (reflections B).card := by
    have key : reflections (B.image f) = (reflections B).image f := by
      ext z
      rw [mem_reflections,mem_image]
      constructor
      · rintro ⟨a,ha,b,hb,rfl⟩
        obtain ⟨s,hs',rfl⟩ := mem_image.mp ha
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
        exact ⟨_,mem_reflections.mpr ⟨s,hs',t,ht,rfl⟩,comm s t⟩
      · rintro ⟨v,hv,rfl⟩
        obtain ⟨s,hs',t,ht,rfl⟩ := mem_reflections.mp hv
        exact ⟨_,mem_image_of_mem _ hs',_,mem_image_of_mem _ ht,(comm s t).symm⟩
    rw [key,card_image_of_injective _ inj]
  constructor
  · rw [← he,card_image_of_injective _ inj,hc]
  · rw [← he]
    intro a ha b hb c hc' h
    obtain ⟨s,hs',rfl⟩ := mem_image.mp ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hc'
    have eq : s = 2*t-u := by apply inj; rw [comm]; linear_combination h
    exact congrArg f (hf _ hs' _ ht _ hu (by rw [eq]; ring))
  · rw [← he,ct]; exact hs
  · rw [← he]
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    rw [← image_erase inj,ct]
    exact hd _ hw

theorem relabel (φ : S →+* K) (hinj : Function.Injective φ)
    (p : ℕ) [CharP K p] (hp : p=0 ∨ p.Prime ∧ 29≤p)
    (A : Finset S) (a d u w : S) (ha : A = {a,a+d,a-4*d,u,u+2*d,w})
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
  have img : A.image f = shape (f u) (f w) := by
    have h₀ : f a = 0 := by simp [f]
    have h₁ : f (a+d) = 1 := by simp [f,hd']
    have h₄ : f (a-4*d) = -4 := by
      simp only [f,map_sub,map_mul,map_ofNat]
      field_simp
      ring
    have h₂ : f (u+2*d) = f u+2 := by
      simp only [f,map_add,map_mul,map_ofNat]
      field_simp
      ring
    rw [ha]
    simp only [image_insert,image_singleton,h₀,h₁,h₄,h₂,shape]
  by_contra! hn
  have H := transport f inj comm hc hf hs hn img
  obtain ⟨z,hz,he⟩ := chart_deletion p hp (f u) (f w) _ rfl H.card H.free H.small
  exact (H.heavy _ hz).not_gt (Nat.lt_succ_of_le he)

theorem prime_chartE (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (a d u w : ZMod p)
    (ha : A = {a,a+d,a-4*d,u,u+2*d,w}) (hc : A.card = 6)
    (hf : ∀ r ∈ A, ∀ s ∈ A, ∀ t ∈ A, r+t=2*s → r=s)
    (hs : ((A ×ˢ A).image (fun q => 2*q.1-q.2)).card ≤ 27) :
    ∃ z ∈ A, (((A.erase z) ×ˢ (A.erase z)).image (fun q => 2*q.1-q.2)).card ≤ 21 := by
  by_cases h : p < 29
  · exact Score27Pilot.small_prime p h _ hc hf hs
  · exact relabel (RingHom.id (ZMod p)) Function.injective_id p (.inr ⟨Fact.out,by omega⟩)
      A a d u w ha hc hf hs

theorem integer_chartE (A : Finset ℤ) (a d u w : ℤ)
    (ha : A = {a,a+d,a-4*d,u,u+2*d,w}) (hc : A.card = 6)
    (hf : ∀ r ∈ A, ∀ s ∈ A, ∀ t ∈ A, r+t=2*s → r=s)
    (hs : ((A ×ˢ A).image (fun q => 2*q.1-q.2)).card ≤ 27) :
    ∃ z ∈ A, (((A.erase z) ×ˢ (A.erase z)).image (fun q => 2*q.1-q.2)).card ≤ 21 :=
  relabel (Int.castRingHom ℚ) Int.cast_injective 0 (.inl rfl) A a d u w ha hc hf hs

#print axioms prime_chartE
#print axioms integer_chartE
end Score27Pilot.E
