module

public import Lemma029.Twists
public import Lemma029.Triples

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc


theorem evenClosed {A : Type} [Field A] [Fintype A] [DecidableEq A]
    {X : Finset A} {u : ℕ} (h : Link.Part X u) (ev : Even u) (hu : 0<u) :
    ∀ x ∈ X, -x ∈ X := by
  let R := univ.filter (fun z : Aˣ => z^u=1)
  have get {x : A} (nz : x≠0) (pow : x^u = 1) : x ∈ R.image Units.val := by
    refine mem_image.mpr ⟨Units.mk0 x nz,mem_filter.mpr ⟨mem_univ _,Units.ext ?_⟩,rfl⟩
    simpa using pow
  have e : X = R.image Units.val := by
    apply eq_of_subset_of_card_le (fun x a => get (h.unit x a) (h.exp x a))
    rw [h.card]
    exact card_image_le.trans (IsCyclic.card_pow_eq_one_le hu)
  intro x a
  rw [e]
  exact get (neg_ne_zero.mpr (h.unit x a)) (by rw [ev.neg_pow,h.exp x a])

theorem cyclotomicReal (A : Type) [Field A] [Fintype A]
    (p r : ℕ) [Fact p.Prime] [CharP A p] (hr : 0 < r) (ev : Even r)
    (dv : r ∣ Fintype.card A-1) (prime : ¬ p ∣ r) : realizes (Fintype.card A) r := by
  obtain ⟨S,h⟩ := Link.parts A r dv
  refine ⟨A,inferInstance,inferInstance,rfl,torus S,?_⟩
  rw [← h.card]
  apply fieldGood (p:=p) (by rwa [h.card]) _ (fun m => h.unit 0 m rfl) (evenClosed h ev hr) h.prod
  rwa [h.card,Ne,ZMod.natCast_eq_zero_iff]

def Label.p25 : Label := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let F := GaloisField 5 2
  let : Fintype F := Fintype.ofFinite F
  have e : Fintype.card F = 25 := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 5 2 (by decide)]; decide
  have h := cyclotomicReal F 5 12 (by decide) (by decide) (by rw [e]; decide) (by decide)
  rw [e] at h
  exact ⟨25,12,h⟩

def Label.trip : Label := by
  let : Nonempty Triple.T := ⟨Triple.start⟩
  exact ⟨35,18,Triple.T,inferInstance,inferInstance,by simp [Triple.T, Piece]; decide,
    Triple.J,by norm_num; exact Triple.good⟩

end NutInc
