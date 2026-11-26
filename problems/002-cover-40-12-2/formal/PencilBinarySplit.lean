import PencilBinary

namespace CoverForty.PencilBinary
open Finset

/-- A pair of center endpoints cannot use different rays if each low word
matches exactly one endpoint. -/
theorem pairs_stay_in_rays (W : Finset Word) (agree : PairwiseAgree W)
    (eight : 8 ≤ W.card) (endpoints : Fin 4 → Bool → Fin 4 × Bool)
    (one : ∀ c w, w ∈ W →
      MatchesOne (endpoints c false).1 (endpoints c true).1
        (endpoints c false).2 (endpoints c true).2 w) :
    ∀ c, (endpoints c false).1 = (endpoints c true).1 := by
  intro c
  by_contra distinct
  have small := one_match_bound W agree distinct (one c)
  omega

/-- Eight distinct endpoints arranged into pairs in single rays put
exactly one center pair in each ray. -/
theorem center_ray_bijective (endpoints : Fin 4 → Bool → Fin 4 × Bool)
    (distinct : Function.Injective (fun cb : Fin 4 × Bool => endpoints cb.1 cb.2))
    (sameRay : ∀ c, (endpoints c false).1 = (endpoints c true).1) :
    Function.Bijective (fun c => (endpoints c false).1) := by
  have injective : Function.Injective (fun c => (endpoints c false).1) := by
    intro c d eq
    have differentBits : (endpoints c false).2 ≠ (endpoints c true).2 := by
      intro h
      have dup : endpoints c false = endpoints c true := Prod.ext (sameRay c) h
      have bad := congrArg Prod.snd (@distinct (c,false) (c,true) dup)
      simp at bad
    have chooseBit : (endpoints c false).2 = (endpoints d false).2 ∨
        (endpoints c true).2 = (endpoints d false).2 := by
      cases a : (endpoints c false).2 <;> cases b : (endpoints c true).2 <;>
        cases h : (endpoints d false).2 <;> simp_all
    rcases chooseBit with h | h
    · exact congrArg Prod.fst (@distinct (c,false) (d,false) (Prod.ext eq h))
    · exact congrArg Prod.fst (@distinct (c,true) (d,false) (Prod.ext ((sameRay c).symm.trans eq) h))
  exact ⟨injective,Finite.surjective_of_injective injective⟩

/-- If one endpoint of every center is present in a word, distinctness of
the endpoints forces those four chosen symbols to cover all four rays. -/
theorem symbols_from_centers {α : Type*} (w : Fin 4 → α)
    (endpoints : Fin 4 → Bool → Fin 4 × α)
    (distinct : Function.Injective (fun cb : Fin 4 × Bool => endpoints cb.1 cb.2))
    (hits : ∀ c, ∃ b, w (endpoints c b).1 = (endpoints c b).2) :
    ∀ i, ∃ c b, endpoints c b = (i,w i) := by
  classical
  choose bit matched using hits
  let ray (c : Fin 4) := (endpoints c (bit c)).1
  have injective : Function.Injective ray := by
    intro c d eq
    have labels : (endpoints c (bit c)).2 = (endpoints d (bit d)).2 := by
      rw [← matched c,← matched d]
      exact congrArg w eq
    exact congrArg Prod.fst (@distinct (c,bit c) (d,bit d) (Prod.ext eq labels))
  intro i
  obtain ⟨c,eq⟩ := Finite.surjective_of_injective injective i
  exact ⟨c,bit c,Prod.ext eq ((matched c).symm.trans (congrArg w eq))⟩

section Encoding
variable {α : Type*} [DecidableEq α]

def encode (alphabet : Fin 4 → Bool → α) (w : Fin 4 → α) : Word :=
  fun i => if w i = alphabet i false then false else true

theorem encode_hit (alphabet : Fin 4 → Bool → α)
    (distinct : ∀ i, Function.Injective (alphabet i))
    {w : Fin 4 → α} {i : Fin 4} {b : Bool} (eq : w i = alphabet i b) :
    encode alphabet w i = b := by
  cases b
  · simp [encode,eq]
  · have ne : alphabet i true ≠ alphabet i false := fun h => Bool.noConfusion (distinct i h)
    simp [encode,eq,ne]

theorem decode_encode (alphabet : Fin 4 → Bool → α)
    (distinct : ∀ i, Function.Injective (alphabet i))
    {w : Fin 4 → α} {i : Fin 4} (mem : ∃ b, w i = alphabet i b) :
    alphabet i (encode alphabet w i) = w i := by
  obtain ⟨b,eq⟩ := mem
  rw [encode_hit alphabet distinct eq,← eq]

theorem encode_hit_iff (alphabet : Fin 4 → Bool → α)
    (distinct : ∀ i, Function.Injective (alphabet i))
    {w : Fin 4 → α} {i : Fin 4} {b : Bool} (mem : ∃ d, w i = alphabet i d) :
    encode alphabet w i = b ↔ w i = alphabet i b := by
  refine ⟨fun eq => ?_,encode_hit alphabet distinct⟩
  have dec := decode_encode alphabet distinct mem
  rw [eq] at dec
  exact dec.symm

theorem encode_family (V : Finset (Fin 4 → α)) (alphabet : Fin 4 → Bool → α)
    (distinct : ∀ i, Function.Injective (alphabet i))
    (mem : ∀ w ∈ V, ∀ i, ∃ b, w i = alphabet i b)
    (agree : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∃ i, u i = v i) :
    (V.image (encode alphabet)).card = V.card ∧ PairwiseAgree (V.image (encode alphabet)) := by
  have inj : Set.InjOn (encode alphabet) (V : Set (Fin 4 → α)) := by
    intro u hu v hv eq
    funext i
    rw [← decode_encode alphabet distinct (mem u hu i),
      ← decode_encode alphabet distinct (mem v hv i),congrFun eq i]
  refine ⟨card_image_of_injOn inj,?_⟩
  intro u hu v hv different
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  obtain ⟨i,eq⟩ := agree x hx y hy (fun e => different (congrArg (encode alphabet) e))
  exact ⟨i,distinct i ((decode_encode alphabet distinct (mem x hx i)).trans
    (eq.trans (decode_encode alphabet distinct (mem y hy i)).symm))⟩

end Encoding

/-- Ten points with at most nine occurrences of each first bit supply
at least two different binary projections. -/
theorem ten_points_two_patterns {X : Type*} (S : Finset X) (proj : X → Pattern)
    (ten : 10 ≤ S.card) (cap : ∀ b, (S.filter (fun x => (proj x).1 = b)).card ≤ 9) :
    2 ≤ (S.image proj).card := by
  by_contra! small
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have same (y : X) (hy : y ∈ S) : proj x = proj y :=
    card_le_one.mp (show (S.image proj).card ≤ 1 by omega) _ (mem_image_of_mem _ hx)
      _ (mem_image_of_mem _ hy)
  have sub : S ⊆ S.filter (fun y => (proj y).1 = (proj x).1) := by
    intro y hy
    exact mem_filter.mpr ⟨hy,(congrArg Prod.fst (same y hy)).symm⟩
  have le := (card_le_card sub).trans (cap (proj x).1)
  omega

/-- Two exterior spare groups whose projections agree with every low
word on their respective pairs force at most four low words. -/
theorem spare_words_bound {X : Type*} (W : Finset Word) (P Q : Finset X)
    (projP projQ : X → Pattern) {i j k l : Fin 4}
    (covers : ∀ n : Fin 4, n = i ∨ n = j ∨ n = k ∨ n = l)
    (pTen : 10 ≤ P.card) (qTen : 10 ≤ Q.card)
    (pCap : ∀ b, (P.filter (fun x => (projP x).1 = b)).card ≤ 9)
    (qCap : ∀ b, (Q.filter (fun x => (projQ x).1 = b)).card ≤ 9)
    (pHits : ∀ w ∈ W, ∀ x ∈ P, w i = (projP x).1 ∨ w j = (projP x).2)
    (qHits : ∀ w ∈ W, ∀ x ∈ Q, w k = (projQ x).1 ∨ w l = (projQ x).2) :
    W.card ≤ 4 := by
  apply two_pair_bound W (P.image projP) (Q.image projQ) covers
    (ten_points_two_patterns P projP pTen pCap) (ten_points_two_patterns Q projQ qTen qCap)
  · intro w hw p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact pHits w hw x hx
  · intro w hw p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact qHits w hw x hx

/-- A third symbol on either opposite ray can be coded by a missing bit.
It gives two binary completions with the same agreement property. -/
theorem spare_partial_patterns {X : Type*} (W : Finset Word) (words : W.Nonempty)
    (S : Finset X) (proj : X → Option Bool × Option Bool) {i j : Fin 4}
    (ten : 10 ≤ S.card)
    (cap : ∀ b, (S.filter (fun x => (proj x).1 = some b)).card ≤ 9)
    (hits : ∀ w ∈ W, ∀ x ∈ S, (proj x).1 = some (w i) ∨ (proj x).2 = some (w j)) :
    ∃ A : Finset Pattern, 2 ≤ A.card ∧
      ∀ w ∈ W, ∀ p ∈ A, w i = p.1 ∨ w j = p.2 := by
  classical
  by_cases known : ∀ x ∈ S, ∃ a b, proj x = (some a,some b)
  · let total (x : X) := ((proj x).1.getD false,(proj x).2.getD false)
    have get (x : X) (hx : x ∈ S) :
        proj x = (some (total x).1,some (total x).2) := by
      obtain ⟨a,b,h⟩ := known x hx
      simp [total,h]
    have cap' (b : Bool) : (S.filter (fun x => (total x).1 = b)).card ≤ 9 := by
      apply le_trans (card_le_card _) (cap b)
      intro x hx
      obtain ⟨mem,eq⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem,(congrArg Prod.fst (get x mem)).trans (congrArg some eq)⟩
    refine ⟨S.image total,ten_points_two_patterns S total ten cap',?_⟩
    intro w hw p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    have h := hits w hw x hx
    rw [get x hx] at h
    simpa [eq_comm] using h
  · push Not at known
    obtain ⟨x,hx,missing⟩ := known
    rcases h : proj x with ⟨a,b⟩
    cases a with
    | none =>
      cases b with
      | none =>
        obtain ⟨w,hw⟩ := words
        have bad := hits w hw x hx
        simp [h] at bad
      | some b =>
        refine ⟨{(false,b),(true,b)},by simp,?_⟩
        intro w hw p hp
        have hit := hits w hw x hx
        have same : w j = b := by simpa [h,eq_comm] using hit
        rcases mem_insert.mp hp with rfl | hp
        · exact Or.inr same
        · obtain rfl := mem_singleton.mp hp
          exact Or.inr same
    | some a =>
      cases b with
      | none =>
        refine ⟨{(a,false),(a,true)},by simp,?_⟩
        intro w hw p hp
        have hit := hits w hw x hx
        have same : w i = a := by simpa [h,eq_comm] using hit
        rcases mem_insert.mp hp with rfl | hp
        · exact Or.inl same
        · obtain rfl := mem_singleton.mp hp
          exact Or.inl same
      | some b => exact False.elim (missing a b h)

/-- Index the center pairs of the first spare by 0 and 1 and those of
the second spare by 2 and 3. Each spare's exterior group must hit all
low words on the two centers belonging to the other spare. -/
theorem split_spare_partial_impossible {X : Type*} (W : Finset Word) (eight : 8 ≤ W.card)
    (S T : Finset X) (projS projT : X → Option Bool × Option Bool)
    (sTen : 10 ≤ S.card) (tTen : 10 ≤ T.card)
    (sCap : ∀ b, (S.filter (fun x => (projS x).1 = some b)).card ≤ 9)
    (tCap : ∀ b, (T.filter (fun x => (projT x).1 = some b)).card ≤ 9)
    (sHits : ∀ w ∈ W, ∀ x ∈ S, (projS x).1 = some (w 2) ∨ (projS x).2 = some (w 3))
    (tHits : ∀ w ∈ W, ∀ x ∈ T, (projT x).1 = some (w 0) ∨ (projT x).2 = some (w 1)) :
    False := by
  have nonempty : W.Nonempty := card_pos.mp (by omega)
  obtain ⟨A,atLeastA,agreeA⟩ := spare_partial_patterns W nonempty S projS sTen sCap sHits
  obtain ⟨B,atLeastB,agreeB⟩ := spare_partial_patterns W nonempty T projT tTen tCap tHits
  have covers : ∀ n : Fin 4, n = 2 ∨ n = 3 ∨ n = 0 ∨ n = 1 := by decide
  have small := two_pair_bound W A B covers atLeastA atLeastB agreeA agreeB
  omega

#print axioms pairs_stay_in_rays
#print axioms center_ray_bijective
#print axioms symbols_from_centers
#print axioms encode_family
#print axioms spare_words_bound
#print axioms spare_partial_patterns
#print axioms split_spare_partial_impossible
end CoverForty.PencilBinary
