import TinyNineLocal
import TinyNineNarrow

namespace Interval.Crank.Verify
open Interval.Rotor (Form Fits Matrix span norm stage digit step dfa cap clipped Cropped stage_right stage_next stage_lt norm_end stage_end stage_zero stage_wrap norm_zero stage_tail)
open Interval.Rotor.Verify (Space Hop mrow srow register trans validM validS four at4 every atEvery feed useS subcheck)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

variable {F : Form} {k q a i j d p s w e b h : Nat} {A T : Matrix} {R : Nat → Space} {J : Nat → Hop}

def Main (F : Form) (a : Nat) (R : Nat → Space) : MainRel := fun i d p f =>
  ∃ b, validM F (norm F (stage F a i)) (R (norm F (stage F a i))) b d p f = true

def Minus (F : Form) (a : Nat) (R : Nat → Space) : SubRel := fun i d s w e =>
  ∃ b, validS F (norm F (stage F a i)) (R (norm F (stage F a i))) b d s w e = true

theorem norm_small (h : j < span F) : norm F j ≠ span F := by unfold span at h; unfold norm span; split <;> omega

theorem getM {f : Nat → Nat} {D : Space} (hj : j < span F)
    (ok : validM F (norm F j) D b d p f = true) :
    b < D.nm ∧ digit (mrow F D b) 0 = d ∧ digit (mrow F D b) 1 = p ∧
    ∀ t, t ≤ F.c-1 → register (mrow F D b) t = f t := by
  simp only [validM, norm_small hj, ↓reduceIte, Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨a,c⟩,g⟩,u⟩ := ok
  refine ⟨a,c,g,?_⟩
  intro t ht
  have := F.lower
  exact eq_of_beq (atEvery (p:=fun i => register (mrow F D b) i == f i) u (show t < F.c by omega))

theorem replaceF {j b d p : Nat} {D : Space} {f g : Nat → Nat}
    (hf : ∀ t, t ≤ F.c-1 → f t = g t) :
    validM F j D b d p f = validM F j D b d p g := by
  have aux {n : Nat} (le : n ≤ F.c) (z : Nat) :
      every (fun i => register z i == f i) n = every (fun i => register z i == g i) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [every,every,hf n (by omega),ih (by omega)]
  simp only [validM,aux (Nat.le_refl F.c)]

theorem eq_alive (ha : Fits F a) (hc : F.c=9) (hi : i<a) :
    alive F k q (stage F a i) h = true ↔ (q < k+h ∧ live a q i) := by
  simp only [alive,decide_eq_true_eq,stage_live ha hc hi]

theorem pass_laws (cert : Pass F k q A T d p R J) (ha : Fits F a) (hc : F.c=9) :
    Laws F a k q (dfa F A a) (dfa F T a) (Main F a R) (Minus F a R) := by
  have gates (i : Nat) (hi : i<a) := cert.ok _ (stage_lt ha hi)
  constructor
  · intro i h hi hh
    have g := gates i hi
    simp only [node,gate,Bool.and_eq_true] at g
    have c := at4 g.1.1 hh
    simp only [Bool.and_eq_true,beq_iff_eq] at c
    exact c.1
  · intro i d' p' f hi row h hh
    obtain ⟨b,hb⟩ := row
    obtain ⟨bl,hd,hp,hf⟩ := getM (stage_lt ha hi) hb
    have g := gates i hi
    simp only [node,gate,Bool.and_eq_true] at g
    have u := at4 (atEvery g.2 bl) hh
    simp only [useM,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,hd,hp,
      hf (F.c-1) (by omega),eq_alive ha hc hi] at u
    let z := mrow F (R (norm F (stage F a i))) b
    have eqfeed : ∀ l, l ≤ F.c-1 → feed (T (stage F a i)) k q h (register z) l =
        nextF (dfa F T a) k q i h f l := by
      intro l hl
      unfold feed nextF
      rw [show register z 0 = f 0 from hf 0 (by omega),
          show register z (l-1) = f (l-1) from hf _ (by omega)]
      rfl
    let nb := digit (((J (stage F a i)).mm >>> (64*b)) &&& (2^64-1)) h
    let cand := if stage F a i+1=span F then
                  (if trans (T (stage F a i)) (f (F.c-1)) (q-min k q)=1 then 0 else trans (A (stage F a i)) d' h)
                else if nb=0 then 0 else digit (mrow F (R (norm F (stage F a i+1))) (nb-1)) 0
    refine ⟨if q < k+h ∧ live a q i then cand else trans (A (stage F a i)) d' h,?_,?_⟩
    · split
      · rename_i hit
        have t := u.1
        rw [ite_eq_left hit, ite_eq_left hit] at t
        unfold Minus
        rw [stage_next ha hi,stage_wrap ha hi]
        exact ⟨_,t⟩
      · rfl
    · rcases u.2 with low|high
      · exact Or.inl low
      · right
        unfold Main
        rw [stage_next ha hi]
        rw [replaceF eqfeed] at high
        exact ⟨_,high⟩
  · intro d' p' f row
    obtain ⟨b,hb⟩ := row
    simp only [stage_end ha,norm_end F,validM,↓reduceIte,beq_iff_eq] at hb
    omega
  · intro i d' s' w' e' hi hw row h hh
    obtain ⟨b,hb⟩ := row
    have g := gates i hi
    simp only [node,gate,Bool.and_eq_true] at g
    have c (t : Nat) (ht : t<4) := at4 g.1.1 ht
    have dc := c h hh
    simp only [Bool.and_eq_true,beq_iff_eq] at dc
    unfold Minus
    rw [stage_next ha hi]
    rw [validS, ite_eq_right (norm_small (stage_lt ha hi))] at hb
    split at hb
    · rename_i z
      have same := beq_iff_eq.mp hb
      subst e'
      refine ⟨0,?_⟩
      have tr : dfa F A a i d' h = 0 ∨ dfa F T a i s' (postLetter a k q i h w') = 0 := by
        rcases z with rfl|rfl
        · exact Or.inl dc.1
        · right
          have : postLetter a k q i h w'<4 := by
            unfold postLetter
            (repeat' split) <;> omega
          have hv := c _ this
          simp only [Bool.and_eq_true,beq_iff_eq] at hv
          exact hv.2
      by_cases fin : norm F (stage F a i + 1) = span F
      · rw [validS,ite_eq_left fin,beq_iff_eq]
        split <;> omega
      · rw [validS,ite_eq_right fin,ite_eq_left tr]
        simp
    · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hb
      obtain ⟨⟨⟨⟨lb,hd⟩,hs⟩,hw'⟩,he⟩ := hb
      have u := at4 (atEvery g.1.2 lb) hh
      simp only [useS,hd,hs,hw',he] at u
      unfold postLetter
      have := F.right
      simp only [stage_right ha hi (w:=w') (by omega)]
      exact ⟨_,u⟩
  · intro d' s' w' e' _ row
    obtain ⟨b,hb⟩ := row
    simp only [stage_end ha,norm_end F,validS,↓reduceIte,beq_iff_eq] at hb
    split at hb <;> omega

end Interval.Crank.Verify



