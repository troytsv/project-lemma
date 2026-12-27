import WeftBase
namespace Interval.Rotor.Weft
open Verify
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {a k q d p : Nat} {A T : Matrix} {R : Rect Space} {J : Rect Hop}

/-- The numerical checks use only the two distances to the edge, capped on
the left. The relational laws apply at the true columns. -/
theorem laws (cert : Check k q A T d p R J) (ha : Range k a) :
    Laws (model a) a k q (tape A a) (tape T a) (mainAt a R) (subAt a R) := by
  have gates (i : Nat) (hi : i<a) := edges cert ha i hi

  have cc : coord.c = 6 := rfl
  have cm : (model a).c = 6 := rfl
  constructor
  · intro i h hi hh
    have g := gates i hi
    simp only [gate,Bool.and_eq_true] at g
    have c := at4 g.1.1 hh
    simp only [Bool.and_eq_true,beq_iff_eq] at c
    exact c.1
  · intro i d' p' f hi row h hh
    obtain ⟨b,hb⟩ := row
    obtain ⟨bl,hd,hp,hf⟩ := getM (prev_lt hi) hb
    have g := gates i hi
    simp only [gate,Bool.and_eq_true] at g
    have u := at4 (atEvery g.2 bl) hh
    change ∀ l, l ≤ 5 → _ at hf
    simp only [cm,show 6-1=5 from rfl]
    simp only [useM,cc,show 6-1=5 from rfl,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,hd,hp,
      hf 5 (by omega),alive_iff hi] at u
    let z := mrow coord (place R a i) b
    have eqfeed : ∀ l, l ≤ 5 → feed (T (a-i)) k q h (register z) l =
        nextF (tape T a) k q i h f l := by
      intro l hl
      unfold feed nextF
      rw [show register z 0 = f 0 from hf 0 (by omega),
          show register z (l-1) = f (l-1) from hf _ (by omega)]
      rfl
    let nb := digit (((place J a i).mm >>> (64*b)) &&& (2^64-1)) h
    let cand := if phase a i+1=span coord then
                  (if trans (T (a-i)) (f 5) (q-min k q)=1 then 0 else trans (A (a-i)) d' h)
                else if nb=0 then 0 else digit (mrow coord (place R a (i+1)) (nb-1)) 0
    refine ⟨if q < k+h ∧ (q=1 → i+6≤a) then cand else trans (A (a-i)) d' h,?_,?_⟩
    · split
      · rename_i hit
        have t := u.1
        rw [ite_eq_left hit, ite_eq_left hit] at t
        unfold subAt
        change ∃ b, validS coord _ _ b _ _ (5-i) _ = _
        rw [wrap ha.1 hi]
        exact ⟨_,t⟩
      · rfl
    · rcases u.2 with low|high
      · exact Or.inl low
      · right
        unfold mainAt
        rw [show point a (i+1)=norm coord (phase a i+1) from rfl]
        rw [replaceF (F:=coord) eqfeed] at high
        exact ⟨_,high⟩
  · intro d' p' f row
    obtain ⟨b,hb⟩ := row
    simp only [point_end ha.1,validM,↓reduceIte,beq_iff_eq] at hb
    omega
  · intro i d' s' w' e' hi hw row h hh
    obtain ⟨b,hb⟩ := row
    have g := gates i hi
    simp only [gate,Bool.and_eq_true] at g
    have c (t : Nat) (ht : t<4) := at4 g.1.1 ht
    have dc := c h hh
    simp only [Bool.and_eq_true,beq_iff_eq] at dc
    unfold subAt
    rw [show point a (i+1)=norm coord (phase a i+1) from rfl]
    unfold point at hb
    rw [validS, ite_eq_right (norm_small (prev_lt hi))] at hb
    split at hb
    · rename_i z
      have same := beq_iff_eq.mp hb
      subst e'
      refine ⟨0,?_⟩
      have tr : tape A a i d' h = 0 ∨ tape T a i s' (postLetter a k q i h w') = 0 := by
        rcases z with rfl|rfl
        · exact Or.inl dc.1
        · right
          have : postLetter a k q i h w'<4 := by
            change w'≤5 at hw
            unfold postLetter
            (repeat' split) <;> omega
          have hv := c _ this
          simp only [Bool.and_eq_true,beq_iff_eq] at hv
          exact hv.2
      by_cases fin : norm coord (phase a i + 1) = span coord
      · rw [validS,ite_eq_left fin,beq_iff_eq]
        split <;> omega
      · rw [validS,ite_eq_right fin,ite_eq_left tr]
        simp
    · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hb
      obtain ⟨⟨⟨⟨lb,hd⟩,hs⟩,hw'⟩,he⟩ := hb
      have u := at4 (atEvery g.1.2 lb) hh
      simp only [useS,hd,hs,hw',he] at u
      unfold postLetter
      change w'≤5 at hw
      simp only [right hi (w:=w') hw]
      exact ⟨_,u⟩
  · intro d' s' w' e' _ row
    obtain ⟨b,hb⟩ := row
    simp only [point_end ha.1,validS,↓reduceIte,beq_iff_eq] at hb
    split at hb <;> omega

#print axioms laws
end Interval.Rotor.Weft

