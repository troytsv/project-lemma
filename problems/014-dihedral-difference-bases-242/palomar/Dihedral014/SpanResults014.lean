module

public import Dihedral014.SpanSpec014
public import Dihedral014.BasisSpan014
public import Dihedral014.Interval014

@[expose] public section

namespace SpanResults014

open DihedralGroup

private theorem component_card {n : ℕ} (S : Finset (DihedralGroup n)) (side : Bool) :
    (BasisSpan014.component S side).card = (SpanSpec014.selected S side).card := by
  classical
  cases side with
  | false =>
    let e : ZMod n ↪ DihedralGroup n := ⟨fun i => r (-i), fun _ _ h => neg_injective (r.inj h)⟩
    have eq : (BasisSpan014.rotations S).map e = SpanSpec014.selected S false := by
      ext g
      cases g with
      | r i =>
        simp [e, SpanSpec014.selected]
        constructor
        · rintro ⟨x,hx,he⟩
          exact (show r (-x) = r i from he) ▸ hx
        · intro hi
          exact ⟨-i,by simpa using hi,by change r (- -i) = r i; simp⟩
      | sr i => simp [e, SpanSpec014.selected]
    exact (Finset.card_map e).symm.trans (congrArg Finset.card eq)
  | true =>
    let e : ZMod n ↪ DihedralGroup n := ⟨sr, fun _ _ h => sr.inj h⟩
    have eq : (BasisSpan014.reflections S).map e = SpanSpec014.selected S true := by
      ext g
      cases g with
      | r i => simp [e, SpanSpec014.selected]
      | sr i =>
        simp [e, SpanSpec014.selected]
        constructor
        · rintro ⟨x,hx,he⟩
          exact (show sr x = sr i from he) ▸ hx
        · intro hi
          exact ⟨i,hi,rfl⟩
    exact (Finset.card_map e).symm.trans (congrArg Finset.card eq)

private theorem physical_progression {n m : ℕ} {S : Finset (DihedralGroup n)} {side : Bool}
    (ap : SpanSpec014.inUnitProgression S side m) : BasisSpan014.PhysicalProgression S side m := by
  classical
  obtain ⟨c,u,h⟩ := ap
  refine ⟨c,u,?_⟩
  cases side with
  | false =>
    intro x hx
    obtain ⟨k,hk⟩ := h (r x) (by simpa [SpanSpec014.selected] using hx)
    exact ⟨k.val,k.isLt,by simpa [mul_comm] using r.inj hk⟩
  | true =>
    intro x hx
    obtain ⟨k,hk⟩ := h (sr x) (by simpa [SpanSpec014.selected] using hx)
    exact ⟨k.val,k.isLt,by simpa [mul_comm] using sr.inj hk⟩

private theorem enclosure_card {n m : ℕ} [NeZero n] (C : Finset (ZMod n))
    (within : ∀ x ∈ C, x.val<m) : C.card≤m := by
  have sub : C.image ZMod.val ⊆ Finset.range m := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (within x hx)
  have le := Finset.card_le_card sub
  rwa [Finset.card_image_of_injective _ (ZMod.val_injective n), Finset.card_range] at le

private theorem sharp_parameters {p m : ℕ} {S : Finset (DihedralGroup (p*p))} {side : Bool}
    (hp : 11≤p) (size : S.card=2*p+1) (basis : SpanSpec014.quotientsCover S)
    (ap : SpanSpec014.inUnitProgression S side m) :
    ∃ r : ℕ, r*(r+1)≤p ∧ p≤4*(m-(SpanSpec014.selected S side).card)+3*r+7 := by
  let _ : NeZero (p*p) := ⟨by positivity⟩
  obtain ⟨C,D,hC,_,cards,prod,mix,same,hi⟩ :=
    BasisSpan014.normalize_basis basis (physical_progression ap)
  have hc := enclosure_card C hi
  rw [size] at cards
  have split : ∃ r : ℕ, (C.card+r=p ∧ D.card=p+1+r) ∨ (D.card+r=p ∧ C.card=p+1+r) := by
    by_cases small : C.card≤p
    · exact ⟨p-C.card,Or.inl ⟨by omega,by omega⟩⟩
    · exact ⟨p-D.card,Or.inr ⟨by omega,by omega⟩⟩
  obtain ⟨r,parts⟩ := split
  have result := Span014.prime_square_span (p:=p) (m:=m) (h:=m-C.card) hp
    (A:=C) (B:=D) rfl rfl (by omega) parts prod hi mix same
  rw [hC,component_card] at result
  exact ⟨r,result⟩

theorem uniform : SpanSpec014.Uniform := by
  intro p m S side hp hc hb ha
  obtain ⟨r,hr,main⟩ := sharp_parameters hp hc hb ha
  have bound : r≤p.sqrt := Nat.le_sqrt.mpr (by nlinarith)
  omega

theorem asymptotic : SpanSpec014.Asymptotic := by
  intro p m t S side hp ht threshold hc hb ha
  obtain ⟨r,hr,main⟩ := sharp_parameters hp hc hb ha
  let h := m-(SpanSpec014.selected S side).card
  change p ≤ 4*h+3*r+7 at main
  change t*p ≤ 4*t*h+p
  have product := Nat.mul_le_mul_left t main
  zify at ht threshold hr product ⊢
  nlinarith [sq_nonneg ((r : ℤ)-3*t), mul_nonneg (show (0 : ℤ) ≤ t by omega)
    (show (0 : ℤ) ≤ t-1 by omega)]

private theorem allowed_sizes : ∀ a b : Fin 24,
    a.val+b.val=23 → 121≤a.val*b.val → 9≤a.val ∧ a.val≤14 := by decide +kernel

private theorem cases_of_estimate {a m : ℕ} (lo : 9≤a) (hi : a≤14)
    (bound : GapBound014.required_span_11 a ≤ m) : SpanSpec014.Cases a m := by
  have sizes : a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 := by omega
  rcases sizes with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simpa [GapBound014.required_span_11,SpanSpec014.Cases] using bound

theorem order242 : SpanSpec014.Order242 := by
  intro m S side size basis ap
  obtain ⟨C,D,hC,_,cards,prod,mix,same,hi⟩ :=
    BasisSpan014.normalize_basis basis (physical_progression ap)
  rw [size] at cards
  have bounds := allowed_sizes ⟨C.card,by omega⟩ ⟨D.card,by omega⟩ cards prod
  change 9≤C.card ∧ C.card≤14 at bounds
  have hc := enclosure_card C hi
  have cap := BasisSpan014.interval_capacity (by omega : 0<m) same hi
  have result := GapBound014.finite_span_11 C.card D.card m bounds.1 bounds.2 cards hc cap (by
    intro small
    exact Span014.physical_polynomial (m:=m) (h:=m-C.card) (t:=C.card*D.card-121)
      (by omega) small (by omega) (by omega) hi mix same)
  have final := cases_of_estimate bounds.1 bounds.2 result
  rwa [hC,component_card] at final

end SpanResults014
