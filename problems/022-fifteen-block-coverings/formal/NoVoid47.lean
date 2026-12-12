import VoidEnd47
import VoidTight47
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
