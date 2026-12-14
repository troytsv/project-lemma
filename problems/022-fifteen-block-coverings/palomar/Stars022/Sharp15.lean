module

public import Stars022.OriginalRule47
public import Stars022.OriginalTriple47
public import Stars022.VoidPairs47

@[expose] public section

-- VoidTight47.lean
section
open Finset
namespace Stars15.Wide
variable (z : Wide) {s a b c d : Edge} {x y u : Site}

private theorem void_full47 (h : Core47 z) (v : VoidMasks47 z s a b c d x y u) :
    ∀ t ∈ s, deg z.G t ≠ 1 := by
  let D := univ.filter (fun t => deg z.G t = 2)
  have xs := (mem_filter.mp (show s ∈ star z.G x by simp [v.maskX])).2
  have dx : deg z.G x = 3 := (mem_filter.mp
    (show x ∈ univ.filter (fun t => deg z.G t = 3) by simp [v.triples])).2
  have dc : D.card = 4 := by
    have count := (z.count_sites47 h).1
    rw [v.triples] at count
    simp [v.xy,v.xu,v.yu] at count
    unfold D
    omega
  have sub : insert x D ⊆ s := insert_subset_iff.mpr ⟨xs,v.doubles⟩
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_insert_of_notMem (by simp [D,dx] : x ∉ D),dc,h.quints s (by simp [v.rows])])
  intro t ht
  rw [← eq,mem_insert] at ht
  rcases ht with rfl|mem
  · omega
  have two := (mem_filter.mp mem).2
  omega

/-- A four through a triple off s must meet s at a second nonsingle
site. At total cost two it uses the whole budget, so no four can
meet either of the other two triples. -/
private theorem void_touch47 (h : Core47 z) (hs : s ∈ z.G)
    (full : ∀ t ∈ s, deg z.G t ≠ 1)
    (few : (∑ q ∈ z.G, z.tipCount q) ≤ 2)
    (w : Site) (tr : deg z.G w = 3) (off : w ∉ s) (touched : (star z.F w).Nonempty)
    (r : Site) (dr : deg z.G r = 3) (ne : r ≠ w) :
    load z.G z.w r = 93/4 := by
  obtain ⟨p,hp⟩ := touched
  obtain ⟨pf,wp⟩ := mem_filter.mp hp
  let cost := fun p : Edge => ∑ q ∈ z.G, extra p q
  have small : (∑ p ∈ z.F, cost p) ≤ 2 := by
    unfold tipCount at few
    rw [sum_comm] at few
    refine le_trans (le_of_eq ?_) few
    exact sum_congr rfl (fun p _ => sum_congr rfl (fun q _ => by simp [extra,eq_comm,inter_comm]))
  have budget : cost p + ∑ q ∈ z.F.erase p, cost q ≤ 2 := by
    rw [add_comm,sum_erase_add _ _ pf]
    exact small
  have hits := z.site_sum47 h p
  rw [z.size_F pf,z.four_quint_hits47 h p pf] at hits
  have pays : 1 + cost p = (p.filter (fun t => deg z.G t = 2)).card +
      2 * (p.filter (fun t => deg z.G t = 3)).card := by
    unfold cost
    omega
  have wt : w ∈ p.filter (fun t => deg z.G t = 3) := mem_filter.mpr ⟨wp,tr⟩
  have two : 2 ≤ cost p := by
    obtain ⟨k,hk⟩ := z.hi s (z.high_in hs) p (z.in_s pf)
    obtain ⟨ks,kp⟩ := mem_inter.mp hk
    have hi := (z.sites47 h k).2
    have lo := (z.sites47 h k).1
    have nonsingle := full k ks
    rcases (show deg z.G k = 2 ∨ deg z.G k = 3 by omega) with dk|dk
    · have md := card_pos.mpr (show (p.filter (fun t => deg z.G t = 2)).Nonempty from
        ⟨k,mem_filter.mpr ⟨kp,dk⟩⟩)
      have mt := card_pos.mpr (show (p.filter (fun t => deg z.G t = 3)).Nonempty from ⟨w,wt⟩)
      omega
    · have wk : w ≠ k := by rintro rfl; contradiction
      have mt := one_lt_card.mpr (show ∃ i ∈ p.filter (fun t => deg z.G t = 3),
        ∃ j ∈ p.filter (fun t => deg z.G t = 3), i ≠ j from ⟨w,wt,k,mem_filter.mpr ⟨kp,dk⟩,wk⟩)
      omega
  have empty : star z.F r = ∅ := by
    by_contra! used
    obtain ⟨q,hq⟩ := used
    obtain ⟨qf,rq⟩ := mem_filter.mp hq
    have rt : r ∈ q.filter (fun t => deg z.G t = 3) := mem_filter.mpr ⟨rq,dr⟩
    by_cases same : q = p
    · subst q
      have mt := one_lt_card.mpr (show ∃ i ∈ p.filter (fun t => deg z.G t = 3),
        ∃ j ∈ p.filter (fun t => deg z.G t = 3), i ≠ j from ⟨r,rt,w,wt,ne⟩)
      omega
    have mt := card_pos.mpr (show (q.filter (fun t => deg z.G t = 3)).Nonempty from ⟨r,rt⟩)
    have bound := mt.trans_le ((z.triple_row47 h q qf).trans
      (single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨same,qf⟩)))
    omega
  have low : load z.F z.w r = 0 := by rw [load,empty,sum_empty]
  have parts := z.parts r
  rw [low,zero_add,h.tight,h.cap] at parts
  exact parts

theorem void_tight47 (h : Core47 z) (v : VoidMasks47 z s a b c d x y u)
    (few : (∑ q ∈ z.G, z.tipCount q) ≤ 2) :
    z.w a + z.w c + z.w d = 93/4 ∧ z.w b + z.w c + z.w d = 93/4 := by
  have hs : s ∈ z.G := by simp [v.rows]
  have full := z.void_full47 h v
  have dx : deg z.G x = 3 := by simp [deg,v.maskX,v.sa,v.sb,v.ab]
  have dy : deg z.G y = 3 := by simp [deg,v.maskY,v.ac,v.ad,v.cd]
  have du : deg z.G u = 3 := by simp [deg,v.maskU,v.bc,v.bd,v.cd]
  have ys : y ∉ s := by
    intro hit
    have bad : s ∈ star z.G y := mem_filter.mpr ⟨hs,hit⟩
    simp [v.maskY,v.sa,v.sc,v.sd] at bad
  have us : u ∉ s := by
    intro hit
    have bad : s ∈ star z.G u := mem_filter.mpr ⟨hs,hit⟩
    simp [v.maskU,v.sb,v.sc,v.sd] at bad
  have total := h.mass
  simp [H,v.rows,v.sa,v.sb,v.sc,v.sd,v.ab,v.ac,v.ad,v.bc,v.bd,v.cd] at total
  have tx : load z.G z.w x = z.w s + (z.w a + z.w b) := by
    simp [load,v.maskX,v.sa,v.sb,v.ab]
  have ty : load z.G z.w y = z.w a + (z.w c + z.w d) := by
    simp [load,v.maskY,v.ac,v.ad,v.cd]
  have tu : load z.G z.w u = z.w b + (z.w c + z.w d) := by
    simp [load,v.maskU,v.bc,v.bd,v.cd]
  have unc (t : Site) (off : star z.F t = ∅) : load z.G z.w t = 93/4 := by
    have low : load z.F z.w t = 0 := by rw [load,off,sum_empty]
    have parts := z.parts t
    rw [low,zero_add,h.tight,h.cap] at parts
    exact parts
  constructor
  · by_cases touched : (star z.F y).Nonempty
    · have other := z.void_touch47 h hs full few y dy ys touched
      have bg : b ∈ z.G := by simp [v.rows]
      exfalso
      linarith only [other x dx v.xy,other u du v.yu.symm,tx,tu,total,z.delta_nonneg,
        z.five_cap47 h.cap b bg (h.quints b bg)]
    linarith only [ty,unc y (not_nonempty_iff_eq_empty.mp touched)]
  · by_cases touched : (star z.F u).Nonempty
    · have other := z.void_touch47 h hs full few u du us touched
      have ag : a ∈ z.G := by simp [v.rows]
      exfalso
      linarith only [other x dx v.xu,other y dy v.yu,tx,ty,total,z.delta_nonneg,
        z.five_cap47 h.cap a ag (h.quints a ag)]
    linarith only [tu,unc u (not_nonempty_iff_eq_empty.mp touched)]

end Stars15.Wide
end

-- NoVoid47.lean
section
open Finset

namespace Stars15.Wide
open VoidArith
variable (z : Wide) {s a b c d : Edge} {x y u : Site}

private noncomputable def asTip (p : Edge) : Tip :=
  ⟨z.w p, z.tipCost p, z.tipCount p⟩

private theorem tip_limits (h : Core47 z) (p : Edge) (hp : p ∈ z.G) :
    Limits z.delta (asTip z p) := by
  obtain ⟨cost,bound,_⟩ := z.extras47 h
  refine ⟨h.weight p hp,z.five_cap47 h.cap p hp (h.quints p hp),(z.tip47 h p hp).2.1,
    (z.tip47 h p hp).2.2,?_,?_⟩
  · exact (single_le_sum (f := z.tipCount) (fun _ _ => Nat.zero_le _) hp).trans cost
  · exact (single_le_sum (f := fun r => (z.tipCount r:ℝ)*z.w r)
      (fun r hr => mul_nonneg (Nat.cast_nonneg _) (z.hw r (z.high_in hr))) hp).trans bound

private theorem rowSum (v : VoidMasks47 z s a b c d x y u)
    {α : Type} [AddCommMonoid α] (f : Edge → α) :
    ∑ r ∈ z.G, f r = f s + f a + f b + f c + f d := by
  simp [v.rows,v.sa,v.sb,v.sc,v.sd,v.ab,v.ac,v.ad,v.bc,v.bd,v.cd,add_assoc]

private theorem tripleUpper (h : Core47 z) (r : Site) :
    load z.G z.w r ≤ 93/4 := by
  have nn : 0 ≤ load z.F z.w r :=
    sum_nonneg (fun p hp => z.hw p (z.in_s (mem_filter.mp hp).1))
  linarith only [nn,z.parts r,h.tight r,h.cap]

private theorem fill_model (h : Core47 z) (v : VoidMasks47 z s a b c d x y u) :
    VoidArith.Model z.delta (asTip z s) (asTip z a) (asTip z b) (asTip z c) (asTip z d)
      (extra s a) (extra s b) (extra s c) (extra s d) := by
  have sg : s ∈ z.G := by simp [v.rows]
  have ag : a ∈ z.G := by simp [v.rows]
  have bg : b ∈ z.G := by simp [v.rows]
  have cg : c ∈ z.G := by simp [v.rows]
  have dg : d ∈ z.G := by simp [v.rows]
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := z.void_pairs47 h v
  have loop (q : Edge) : extra q q = 0 := by simp [extra]
  have rev (r q : Edge) : extra r q = extra q r := by simp [extra,eq_comm,inter_comm]
  have row (r : Edge) (hr : r ∈ z.G) := (z.tip47 h r hr).1
  have rs := row s sg
  have ra := row a ag
  have rb := row b bg
  have rc := row c cg
  have rd := row d dg
  rw [rowSum z v] at rs ra rb rc rd
  rw [rev a s] at ra
  rw [rev b s,rev b a] at rb
  rw [rev c s,rev c a,rev c b] at rc
  rw [rev d s,rev d a,rev d b,rev d c] at rd
  simp only [loop,ab,ac,ad,bc,bd,cd,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,
    zero_add,add_zero] at rs ra rb rc rd
  have deg2 := v.degree
  rw [rowSum z v,loop,zero_add] at deg2
  have ht := h.mass
  rw [H,rowSum z v] at ht
  obtain ⟨cnt,price,_⟩ := z.extras47 h
  rw [rowSum z v] at cnt price
  refine ⟨z.delta_nonneg,h.delta,z.tip_limits h s sg,z.tip_limits h a ag,z.tip_limits h b bg,
    z.tip_limits h c cg,z.tip_limits h d dg,deg2,ht,cnt,price,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [asTip]; linarith only [rs]
  · exact ra
  · exact rb
  · dsimp only [asTip]; linarith only [rc]
  · dsimp only [asTip]; linarith only [rd]
  · simpa [asTip,load,v.maskX,v.sa,v.sb,v.ab,add_assoc] using tripleUpper z h x
  · simpa [asTip,load,v.maskY,v.ac,v.ad,v.cd,add_assoc] using tripleUpper z h y
  · simpa [asTip,load,v.maskU,v.bc,v.bd,v.cd,add_assoc] using tripleUpper z h u
  · intro few
    exact z.void_tight47 h v (by rw [rowSum z v]; exact few)
  · intro clean free
    obtain ⟨i,j,k,ne,si,sj,sk⟩ := z.void_single47 h v c (Or.inl rfl) clean
    exact z.single_cut47 h c s v.sc free ⟨i,j,ne,si,sj⟩ ⟨k,sk⟩
  · intro clean free
    obtain ⟨i,j,k,ne,si,sj,sk⟩ := z.void_single47 h v d (Or.inr rfl) clean
    exact z.single_cut47 h d s v.sd free ⟨i,j,ne,si,sj⟩ ⟨k,sk⟩

/-- The physical incidence obstruction holds for every quint and every
labelling of the remaining rows. -/
theorem no_void47 (h : Core47 z) (s : Edge) (hs : s ∈ z.G)
    (none : ∀ x ∈ s, deg z.G x ≠ 1) : False := by
  obtain ⟨a,b,c,d,x,y,u,v⟩ := z.void_masks47 h s hs none
  exact impossible (fill_model z h v)

theorem every_single47 (h : Core47 z) (s : Edge) (hs : s ∈ z.G) :
    ∃ x, star z.G x = {s} := by
  by_contra none
  apply z.no_void47 h s hs
  intro x hx one
  obtain ⟨r,eq⟩ := card_eq_one.mp (show (star z.G x).card = 1 from one)
  have hit : s ∈ star z.G x := mem_filter.mpr ⟨hs,hx⟩
  rw [eq,mem_singleton] at hit
  apply none
  exact ⟨x,by rw [hit]; exact eq⟩

end Stars15.Wide
end

-- Finish47.lean
section
open Finset
namespace Stars15.Envelope
open Stars15.Inverse

/-- The reduced support contains nine pairwise linear fours.
Together with the original support theorem this keeps all the
four-types used by the unreduced cover under control. -/
theorem sparse_rule : SparseRule := by
  intro s w meet pos cap mass size tight
  let z : Wide := ⟨93/4,le_rfl,by norm_num,s,w,meet,fun p hp => (pos p hp).le,
    by norm_num; exact mass,cap⟩
  by_contra avoid
  have h := z.core47 rfl size tight avoid
  obtain ⟨q,hq,empty⟩ := z.exposed47 h
  exact z.no_void47 h q hq empty

/-- The exact fifteen-block maximum for every integer capacity from 27 onward. -/
theorem maximum47 (k : ℕ) (hk : 27 ≤ k) :
    IsGreatest {v : ℕ | ∃ B : Fin 15 → Finset (Fin v), (∀ i, (B i).card ≤ k) ∧
      ∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} (target k) :=
  maximum_if original_rule sparse_rule k hk

end Stars15.Envelope
end

-- Sharp15.lean
section
open Finset
namespace Stars15.Inverse

theorem mass_max :
    IsGreatest {a : ℝ | ∃ (s : Family) (w : Edge → ℝ),
      (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) ∧
      (∀ p ∈ s, 0 ≤ w p) ∧
      (∀ x : Site, (∑ p ∈ s with x ∈ p, w p) ≤ 1) ∧ (∑ p ∈ s, w p) = a}
      (27/8) := by
  constructor
  · obtain ⟨B,cap,cover⟩ := construct (v:=81) (k:=24) (by decide) (by decide) (by decide)
    obtain ⟨A,n,hi,hc,mass⟩ := physical 81 24 (by decide) B cap cover
    refine ⟨A,fun p => (n p : ℝ)/24,hi,fun _ _ => by positivity,?_,?_⟩
    · intro x
      rw [← sum_div,← Nat.cast_sum,div_le_iff₀ (by norm_num : (0:ℝ)<24),one_mul]
      exact_mod_cast hc x
    · rw [← sum_div,← Nat.cast_sum,mass]
      norm_num
  · rintro a ⟨s,w,hi,hw,cap,rfl⟩
    exact fractional s w hi hw cap

theorem Frame.row_partition {z : Model} (h : Frame z) :
    (rows z).biUnion (fun r => r) = old z ∧
    ∀ r ∈ rows z, ∀ t ∈ rows z, r ≠ t → Disjoint r t := by
  constructor
  · ext x
    constructor
    · intro hx
      obtain ⟨r,hr,xr⟩ := mem_biUnion.mp hx
      obtain ⟨q,_,rfl⟩ := mem_image.mp hr
      exact (mem_inter.mp xr).2
    · intro hx
      have l := h.high_load x
      rw [ite_eq_left hx] at l
      obtain ⟨q,hq⟩ := (star z.G x).nonempty_of_sum_ne_zero (f := z.w)
        (by change load z.G z.w x ≠ 0; linarith)
      obtain ⟨g,xq⟩ := mem_filter.mp hq
      exact mem_biUnion.mpr ⟨q ∩ old z,mem_image_of_mem _ g,mem_inter.mpr ⟨xq,hx⟩⟩
  · intro r hr t ht diff
    obtain ⟨q,g,rfl⟩ := mem_image.mp hr
    exact disjoint_left.mpr fun x xq xt => diff ((h.row_id q g t ht x xt).mp (mem_inter.mp xq).1)

theorem classify (s : Family) (w : Edge → ℝ)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (hw : ∀ p ∈ s, 0 < w p)
    (hc : ∀ x, (∑ p ∈ s with x ∈ p, w p) ≤ 24)
    (hm : 81 ≤ ∑ p ∈ s, w p) :
    let four := s.filter fun p => p.card = 4
    let lines := univ.filter fun i : Site => 0 < (four.filter fun p => i ∈ p).card
    let other := univ \ lines
    let high := s.filter fun p => 4 < p.card
    let classes := high.image fun p => p ∩ lines
    (∑ p ∈ s, w p) = 81 ∧ (∀ i, (∑ p ∈ s with i ∈ p, w p) = 24) ∧
    (∀ p ∈ s, 4 ≤ p.card) ∧ four.card = 9 ∧ lines.card = 12 ∧ other.card = 3 ∧
    (∀ i ∈ lines, (four.filter fun p => i ∈ p).card = 3) ∧
    (∀ p ∈ four, w p = 5) ∧
    (∀ p ∈ four, ∀ q ∈ s, p ≠ q → (p ∩ q).card = 1) ∧
    classes.card = 4 ∧ (classes.biUnion (fun r => r) = lines ∧
      ∀ r ∈ classes, ∀ t ∈ classes, r ≠ t → Disjoint r t) ∧
    (∀ r ∈ classes, r.card = 3) ∧
    (∀ q ∈ high, ∃ r ∈ classes, ∃ x ∈ other, q = r ∪ other.erase x) ∧
    (∀ r ∈ classes, (∑ q ∈ high with q ∩ lines = r, w q) = 9) ∧
    (∀ x ∈ other, (∑ q ∈ high with x ∉ q, w q) = 12) := by
  let z : Model := ⟨s,w,hi,fun p hp => (hw p hp).le,hm,hc⟩
  have h := rigidity z hw
  have rk (p : Edge) (hp : p ∈ s) : 4 ≤ p.card := by
    have lower : (∑ q ∈ s, w q) ≤ ∑ q ∈ s, ((p ∩ q).card : ℝ) * w q := by
      apply sum_le_sum
      intro q hq
      exact le_mul_of_one_le_left (hw q hq).le (by
        exact_mod_cast (show 1 ≤ (p ∩ q).card from card_pos.mpr (hi p hp q hq)))
    rw [load_sum,sum_congr rfl (fun x _ => h.tight x),sum_const,nsmul_eq_mul] at lower
    by_contra! a
    have b : (p.card : ℝ) ≤ 3 := by exact_mod_cast (show p.card ≤ 3 by omega)
    linarith
  exact ⟨h.mass,h.tight,rk,h.nine,h.twelve,h.outside_size,h.three,h.five,h.linear,
    h.four_rows,h.row_partition,h.row_size,h.grid,h.row_sum,h.col_sum⟩

end Stars15.Inverse
end
