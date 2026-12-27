module

public import Lemma034.Footprint

@[expose] public section

/- Parity of a symmetric perfect pairing, allowing a possible exceptional fixed point. -/

namespace Chomp.Fan
open Numbers Series Exchange Box

variable {S U V : Pool} {m b x y z a d j f n k N : Nat}

def paired (U : Pool) (R : Nat → Nat → Prop) :=
  (∀ i, U i → ∃ j, U j ∧ R i j) ∧
  (∀ i j, R i j → R j i) ∧
  ∀ i j k, U i → U j → U k → R i j → R i k → j=k

theorem twins {R : Nat → Nat → Prop} (p : paired U R)
    (bd : ∀ i, U i → i<N) (ne : ∀ i, U i → ¬ R i i) :
    num N U %2=0 := by
  let L (i : Nat) := ∃ j, U j ∧ R i j ∧ i<j
  have inv (i j : Nat) (a : U i) (b : U j) (r : R i j) :
      L i ↔ i<j := by
    constructor
    · rintro ⟨k,h,s,t⟩
      rwa [p.2.2 i k j a h b s r] at t
    exact fun h => ⟨_,b,r,h⟩
  have opp (i j : Nat) (a : U i) (b : U j) (r : R i j) :
      L i ↔ ¬ L j := by
    rw [inv i j a b r,inv j i b a (p.2.1 i j r)]
    have : i≠j := by rintro rfl;exact ne i a r
    omega
  have w : num N (fun i => U i ∧ L i) = num N (fun i => U i ∧ ¬L i) := by
    apply Nat.le_antisymm
    · apply Box.inject R
      · rintro i _ ⟨a,h⟩
        obtain ⟨j,b,r⟩ := p.1 i a
        exact ⟨j,bd _ b,⟨b,(opp _ _ a b r).mp h⟩,r⟩
      · exact fun j _ b i _ a r k _ c s => p.2.2 j i k b.1 a.1 c.1
          (p.2.1 _ _ r) (p.2.1 _ _ s)
    apply Box.inject R
    · rintro i _ ⟨a,h⟩
      obtain ⟨j,b,r⟩ := p.1 i a
      exact ⟨j,bd _ b,⟨b,(opp _ _ b a (p.2.1 _ _ r)).mpr h⟩,r⟩
    · exact fun j _ b i _ a r k _ c s => p.2.2 j i k b.1 a.1 c.1
        (p.2.1 _ _ r) (p.2.1 _ _ s)
  have := splitNum N U L
  omega

end Chomp.Fan
