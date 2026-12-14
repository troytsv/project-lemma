module

public import Chomp026.Pass
public import Chomp026.PhaseFacts
public import Chomp026.Narrow

@[expose] public section

namespace Six.Verify
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

variable {k q a i j d p s w e b h : Nat} {A T : Matrix} {R : Nat → Space} {J : Nat → Hop}

def Main (a : Nat) (R : Nat → Space) : MainRel := fun i d p f =>
  ∃ b, validM (norm (stage a i)) (R (norm (stage a i))) b d p f = true

def Minus (a : Nat) (R : Nat → Space) : SubRel := fun i d s w e =>
  ∃ b, validS (norm (stage a i)) (R (norm (stage a i))) b d s w e = true

theorem norm_small (h : j < 41) : norm j ≠ 41 := by unfold norm; split <;> omega

theorem getM {f : Nat → Nat} {D : Space} (hj : j < 41)
    (ok : validM (norm j) D b d p f = true) :
    b < D.nm ∧ digit (mrow D b) 0 = d ∧ digit (mrow D b) 1 = p ∧
    ∀ t, t ≤ 5 → register (mrow D b) t = f t := by
  simp only [validM, norm_small hj, ↓reduceIte, Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,c⟩,g⟩,u0⟩,u1⟩,u2⟩,u3⟩,u4⟩,u5⟩ := ok
  refine ⟨a,c,g,?_⟩
  intro t ht
  have : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact u0
  · exact u1
  · exact u2
  · exact u3
  · exact u4
  · exact u5

theorem replaceF {j b d p : Nat} {D : Space} {f g : Nat → Nat}
    (hf : ∀ t, t ≤ 5 → f t = g t) :
    validM j D b d p f = validM j D b d p g := by
  simp only [validM,hf 0 (by decide),hf 1 (by decide),hf 2 (by decide),hf 3 (by decide),
    hf 4 (by decide),hf 5 (by decide)]

theorem eq_alive (ha : 39 ≤ a) (ho : a%2=1) (hi : i<a) :
    alive k q (stage a i) h = true ↔ (q < k+h ∧ (q=1 → i+6≤a)) := by
  have := stage_right ha ho hi (w:=5) (by decide)
  simp only [alive,decide_eq_true_eq]
  omega

theorem pass_laws (cert : Pass k q A T d p R J) (ha : 39 ≤ a) (ho : a%2=1) :
    Laws a k q (dfa A a) (dfa T a) (Main a R) (Minus a R) := by
  have gates (i : Nat) (hi : i<a) := cert.ok _ (stage_lt ha ho hi)
  constructor
  · intro i h hi hh
    have g := gates i hi
    simp only [node,gate,Bool.and_eq_true] at g
    have c := at4 g.1.1 hh
    simp only [Bool.and_eq_true,beq_iff_eq] at c
    exact c.1
  · intro i d' p' f hi row h hh
    obtain ⟨b,hb⟩ := row
    obtain ⟨bl,hd,hp,hf⟩ := getM (stage_lt ha ho hi) hb
    have g := gates i hi
    simp only [node,gate,Bool.and_eq_true] at g
    have u := at4 (atEvery g.2 bl) hh
    simp only [useM,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,hd,hp,
      hf 5 (by decide),eq_alive ha ho hi] at u
    let z := mrow (R (norm (stage a i))) b
    have eqfeed : ∀ l, l ≤ 5 → feed (T (stage a i)) k q h (register z) l =
        nextF (dfa T a) k q i h f l := by
      intro l hl
      unfold feed nextF
      rw [show register z 0 = f 0 from hf 0 (by decide),
          show register z (l-1) = f (l-1) from hf _ (by omega)]
      rfl
    let nb := digit (((J (stage a i)).mm >>> (64*b)) &&& (2^64-1)) h
    let cand := if stage a i=40 then
                  (if trans (T (stage a i)) (f 5) (q-min k q)=1 then 0 else trans (A (stage a i)) d' h)
                else if nb=0 then 0 else digit (mrow (R (norm (stage a i+1))) (nb-1)) 0
    refine ⟨if q < k+h ∧ (q=1 → i+6≤a) then cand else trans (A (stage a i)) d' h,?_,?_⟩
    · split
      · rename_i hit
        have t := u.1
        rw [ite_eq_left hit, ite_eq_left hit] at t
        unfold Minus
        rw [stage_next ha ho hi,stage_wrap ha ho hi]
        exact ⟨_,t⟩
      · rfl
    · rcases u.2 with low|high
      · exact Or.inl low
      · right
        unfold Main
        rw [stage_next ha ho hi]
        rw [replaceF eqfeed] at high
        exact ⟨_,high⟩
  · intro d' p' f row
    obtain ⟨b,hb⟩ := row
    simp only [stage_end ha ho,show norm 41=41 from rfl,validM,↓reduceIte,beq_iff_eq] at hb
    omega
  · intro i d' s' w' e' hi hw row h hh
    obtain ⟨b,hb⟩ := row
    have g := gates i hi
    simp only [node,gate,Bool.and_eq_true] at g
    have c (t : Nat) (ht : t<4) := at4 g.1.1 ht
    have dc := c h hh
    simp only [Bool.and_eq_true,beq_iff_eq] at dc
    unfold Minus
    rw [stage_next ha ho hi]
    rw [validS, ite_eq_right (norm_small (stage_lt ha ho hi))] at hb
    split at hb
    · rename_i z
      have same := beq_iff_eq.mp hb
      subst e'
      refine ⟨0,?_⟩
      have tr : dfa A a i d' h = 0 ∨ dfa T a i s' (postLetter a k q i h w') = 0 := by
        rcases z with rfl|rfl
        · exact Or.inl dc.1
        · right
          have : postLetter a k q i h w'<4 := by
            unfold postLetter
            (repeat' split) <;> omega
          have hv := c _ this
          simp only [Bool.and_eq_true,beq_iff_eq] at hv
          exact hv.2
      by_cases fin : norm (stage a i + 1) = 41
      · rw [validS,ite_eq_left fin,beq_iff_eq]
        split <;> omega
      · rw [validS,ite_eq_right fin,ite_eq_left tr]
        simp
    · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hb
      obtain ⟨⟨⟨⟨lb,hd⟩,hs⟩,hw'⟩,he⟩ := hb
      have u := at4 (atEvery g.1.2 lb) hh
      simp only [useS,hd,hs,hw',he] at u
      unfold postLetter
      simp only [stage_right ha ho hi (w:=w') (by omega)]
      exact ⟨_,u⟩
  · intro d' s' w' e' _ row
    obtain ⟨b,hb⟩ := row
    simp only [stage_end ha ho,show norm 41=41 from rfl,validS,↓reduceIte,beq_iff_eq] at hb
    split at hb <;> omega

end Six.Verify
