import SinglePlus47
import Graph47
import Fan47
import Hit47

open Finset
namespace Stars15.Wide

/-- Label the five quint rows in the order of the contact classification.
The first row cannot carry all three units. -/
structure Five47 (z : Wide) (a b c d e : Edge) : Prop where
  cases : Seven47 a b c d e
  limited : extra a b + extra a c + extra a d + extra a e ≠ 3
  sa : Scalar47 z.delta (z.w a) (z.tipCost a) (z.tipCount a)
  sb : Scalar47 z.delta (z.w b) (z.tipCost b) (z.tipCount b)
  sc : Scalar47 z.delta (z.w c) (z.tipCost c) (z.tipCount c)
  sd : Scalar47 z.delta (z.w d) (z.tipCost d) (z.tipCount d)
  se : Scalar47 z.delta (z.w e) (z.tipCost e) (z.tipCount e)
  mass : z.w a + z.w b + z.w c + z.w d + z.w e = 147/4-4*z.delta
  count : z.tipCount a + z.tipCount b + z.tipCount c + z.tipCount d + z.tipCount e ≤ 3
  price : (z.tipCount a:ℝ)*z.w a + (z.tipCount b:ℝ)*z.w b + (z.tipCount c:ℝ)*z.w c + (z.tipCount d:ℝ)*z.w d + (z.tipCount e:ℝ)*z.w e ≤ 15-20*z.delta
  ra : 4*z.w a + ((extra a b:ℝ)*z.w b + (extra a c:ℝ)*z.w c + (extra a d:ℝ)*z.w d + (extra a e:ℝ)*z.w e)
       + z.tipCost a = 153/4-z.delta
  rb : 4*z.w b + ((extra a b:ℝ)*z.w a + (extra b c:ℝ)*z.w c + (extra b d:ℝ)*z.w d + (extra b e:ℝ)*z.w e)
       + z.tipCost b = 153/4-z.delta
  rc : 4*z.w c + ((extra a c:ℝ)*z.w a + (extra b c:ℝ)*z.w b + (extra c d:ℝ)*z.w d + (extra c e:ℝ)*z.w e)
       + z.tipCost c = 153/4-z.delta
  rd : 4*z.w d + ((extra a d:ℝ)*z.w a + (extra b d:ℝ)*z.w b + (extra c d:ℝ)*z.w c + (extra d e:ℝ)*z.w e)
       + z.tipCost d = 153/4-z.delta
  re : 4*z.w e + ((extra a e:ℝ)*z.w a + (extra b e:ℝ)*z.w b + (extra c e:ℝ)*z.w c + (extra d e:ℝ)*z.w d)
       + z.tipCost e = 153/4-z.delta
  tight : z.tipCount a + z.tipCount b + z.tipCount c + z.tipCount d + z.tipCount e < 3 →
    Hits47 (z.w a) (z.w b) (z.w c) (z.w d) (z.w e)

variable (z : Wide)

private theorem five_sum {a b c d e : Edge} (eq : z.G = {a,b,c,d,e})
    (nd : [a,b,c,d,e].Nodup) {M : Type} [AddCommMonoid M] (f : Edge → M) :
    ∑ q ∈ z.G, f q = f a + f b + f c + f d + f e := by
  obtain ⟨h1,r1⟩ := List.nodup_cons.mp nd
  obtain ⟨h2,r2⟩ := List.nodup_cons.mp r1
  obtain ⟨h3,r3⟩ := List.nodup_cons.mp r2
  have na : a ∉ ({b,c,d,e} : Family) := by simpa using h1
  have nb : b ∉ ({c,d,e} : Family) := by simpa using h2
  have nc : c ∉ ({d,e} : Family) := by simpa using h3
  have ne : d ≠ e := by simpa using r3
  simp only [eq,sum_insert na,sum_insert nb,sum_insert nc,sum_pair ne,add_assoc]

theorem five47 (h : Core47 z) (singles : ∀ q ∈ z.G, ∃ x, star z.G x = {q}) :
    ∃ a b c d e : Edge, z.G = {a,b,c,d,e} ∧ Five47 z a b c d e := by
  have six : ordered z.G = 6 := by
    have lo := z.many_triples47 h
    have up := z.few_triples47 h
    have co := (z.count_sites47 h).2
    omega
  obtain ⟨a,b,c,d,e,eq,nd,pat⟩ := graph47 z.G h.five six
  have ha : a ∈ z.G := by simp [eq]
  have hb : b ∈ z.G := by simp [eq]
  have hc : c ∈ z.G := by simp [eq]
  have hd : d ∈ z.G := by simp [eq]
  have he : e ∈ z.G := by simp [eq]
  have flip (p q : Edge) : extra p q = extra q p := by simp [extra,eq_comm,inter_comm]
  have loop (q : Edge) : extra q q = 0 := by simp [extra]
  have limited : extra a b + extra a c + extra a d + extra a e ≠ 3 := by
    intro bad
    apply z.no_fan47 h six a ha
    simpa only [z.five_sum eq nd,loop,zero_add] using bad
  have good (q : Edge) (hq : q ∈ z.G) := z.scalar47 h q hq (singles q hq)
  refine ⟨a,b,c,d,e,eq,pat,limited,good a ha,good b hb,good c hc,good d hd,good e he,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [H,z.five_sum eq nd] using h.mass
  · simpa only [z.five_sum eq nd] using (z.extras47 h).1
  · simpa only [z.five_sum eq nd] using (z.extras47 h).2.1
  · simpa only [z.five_sum eq nd,loop,Nat.cast_zero,zero_mul,zero_add,add_zero] using
      (z.tip47 h a ha).1
  · simpa only [z.five_sum eq nd,loop,Nat.cast_zero,zero_mul,zero_add,add_zero,flip b a] using
      (z.tip47 h b hb).1
  · simpa only [z.five_sum eq nd,loop,Nat.cast_zero,zero_mul,zero_add,add_zero,flip c a,flip c b] using
      (z.tip47 h c hc).1
  · simpa only [z.five_sum eq nd,loop,Nat.cast_zero,zero_mul,zero_add,add_zero,flip d a,flip d b,flip d c] using
      (z.tip47 h d hd).1
  · simpa only [z.five_sum eq nd,loop,Nat.cast_zero,zero_mul,zero_add,add_zero,flip e a,flip e b,flip e c,flip e d] using
      (z.tip47 h e he).1
  · intro small
    apply z.hit47 h eq
    simpa only [z.five_sum eq nd] using small

end Stars15.Wide
