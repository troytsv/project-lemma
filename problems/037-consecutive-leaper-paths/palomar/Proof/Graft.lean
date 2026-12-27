module

public import Proof.Dock

@[expose] public section

namespace Thin

variable {r n k l t q : Nat} {x y : Point} {c : Bool} {A B C : Trace Point}

theorem shift_inj (e : shift t x = shift t y) : x = y :=
  Prod.ext (show (shift t x).1 = (shift t y).1 from congrArg Prod.fst e)
    (Nat.add_right_cancel (show x.2+t=y.2+t from congrArg Prod.snd e))

theorem shift_add (x : Point) (i j : Nat) : shift j (shift i x) = shift (i+j) x := by
  simp only [shift,Nat.add_assoc]

theorem shift_zero (x : Point) : shift 0 x = x := rfl

def moved (A : Trace Point) (t : Nat) : Trace Point :=
  A.map (shift t) (fun _ _ _ _ e => shift_inj e)

theorem shifted_mem : (moved A t).Has (shift t x) ↔ A.Has x := by
  rw [moved,Trace.map_has]
  constructor
  · rintro ⟨y,h,e⟩
    exact shift_inj e ▸ h
  exact fun h => ⟨x,h,rfl⟩

theorem shift_bond (e : A.Bond c x y) : (moved A t).Bond c (shift t x) (shift t y) := by
  cases c
  · rw [Trace.bond_false] at e ⊢
    obtain ⟨i,j,hi,hj,d,rfl,rfl⟩ := e
    exact ⟨i,j,hi,hj,d,rfl,rfl⟩
  rw [Trace.bond_true] at e ⊢
  exact Trace.map_edge e

theorem shift_valid (p : A.Valid c (Jump r)) : (moved A t).Valid c (Jump r) := by
  have still {u v : Point} (j : Jump r u v) : Jump r (shift t u) (shift t v) := by
    simp only [Jump,shift,Direct] at j ⊢
    omega
  intro x y h
  cases c
  · rw [Trace.bond_false] at h
    obtain ⟨i,j,a,b,g,rfl,rfl⟩ := h
    exact still (p (x:=A.f i) (y:=A.f j) (.inl ⟨i,j,a,b,g,rfl,rfl⟩))
  rw [Trace.bond_true] at h
  obtain ⟨i,j,a,b,g,rfl,rfl⟩ := h
  exact still (p (x:=A.f i) (y:=A.f j) (Trace.bond_true.2 ⟨i,j,a,b,g,rfl,rfl⟩))

theorem away_shift {u v : Point} (p : ¬ Ends u v x y) :
    ¬ Ends (shift t u) (shift t v) (shift t x) (shift t y) := by
  rintro (⟨e,f⟩|⟨e,f⟩)
  · exact p (.inl ⟨shift_inj e,shift_inj f⟩)
  exact p (.inr ⟨shift_inj e,shift_inj f⟩)

theorem moved_apart {a : Nat} (F : Panel r a k B) : (moved A (4*r+2)).Apart B := by
  intro z h g
  obtain ⟨u,_,rfl⟩ := Trace.map_has.1 h
  have low := (F.inside g).2
  change u.2+(4*r+2)<4*r+2 at low
  omega

structure Ready (r n k l : Nat) (c : Bool) (A : Trace Point) : Prop where
  inside : ∀ ⦃z⦄, A.Has z → OnBoard r n z
  valid : A.Valid c (Jump r)
  left0 : A.Bond c (lm r 0 k) (le r 0 k)
  left1 : A.Bond c (lm r 1 l) (le r 1 l)

/-- The insertion specifies which contacts survive, preserves the order
    of the old listing and introduces every new middle square. -/
structure Gain (r n k l t : Nat) (c : Bool) (A C : Trace Point) : Prop where
  ready : Ready r (n+t) k l c C
  size : C.n = A.n + 2*(r+1)*t
  order : A.Embeds C c (shift t)
  old : ∀ z, C.Has (shift t z) ↔ A.Has z
  middle : ∀ z, z.2 < t → Band r z → C.Has z
  kept : ∀ {x y}, A.Bond c x y → ¬ Ends (lm r 0 k) (le r 0 k) x y →
    ¬ Ends (lm r 1 l) (le r 1 l) x y → C.Bond c (shift t x) (shift t y)

theorem gain_one (hr : 3≤r) (hk : k<r) (hl : l<r) (F : Ready r n k l c A) :
    ∃ C, Gain r n k l (4*r+2) c A C := by
  obtain ⟨P,E⟩ := panel hr (a:=0) (by decide) hk
  obtain ⟨Q,D⟩ := panel hr (a:=1) (by decide) hl
  have h0 := left_boundary (a:=0) (by decide) hk
  have h1 := left_boundary (a:=1) (by decide) hl
  have gp : (moved A (4*r+2)).Apart P := moved_apart E
  have gq : (moved A (4*r+2)).Apart Q := moved_apart D
  obtain ⟨B,S,b⟩ := panel_add hr E (shift_valid F.valid) gp (shift_bond F.left0)
  have apt : B.Apart Q := by
    intro z hb hq
    rcases (S.mem z).1 hb with i | i
    · exact gq i hq
    have := (E.same i).symm.trans (D.same hq)
    contradiction
  have ne : ¬ Ends (lm r 0 k) (le r 0 k) (lm r 1 l) (le r 1 l) := by
    rintro (⟨e,_⟩|⟨e,_⟩)
    · have := (h1.2.2.2.2.symm.trans (congrArg (family r) e)).trans h0.2.2.2.2
      contradiction
    have : 0=r := congrArg Prod.snd e
    omega
  obtain ⟨C,H,d⟩ := panel_add hr D S.valid apt (S.kept (shift_bond F.left1) (away_shift ne))
  have bd : C.Bond c (lm r 0 k) (le r 0 k) := by
    apply H.kept (.inl b)
    rintro (⟨e,_⟩ | ⟨e,_⟩)
    · have : 0=0+(4*r+2) := congrArg Prod.snd e
      omega
    have : 0=r+(4*r+2) := congrArg Prod.snd e
    omega
  have fit {z : Point} (i : OnBoard r (4*r+2) z) : OnBoard r (n+(4*r+2)) z :=
    ⟨i.1,Nat.lt_of_lt_of_le i.2 (Nat.le_add_left _ _)⟩
  refine ⟨C,⟨⟨?_,H.valid,bd,.inl d⟩,?_,?_,?_,?_,?_⟩⟩
  · intro z h
    rw [H.mem,S.mem] at h
    rcases h with (j | j) | j
    · obtain ⟨u,hu,rfl⟩ := Trace.map_has.1 j
      have h' := F.inside hu
      exact ⟨h'.1,Nat.add_lt_add_right h'.2 _⟩
    · exact fit (E.inside j)
    exact fit (D.inside j)
  · rw [H.size,S.size,E.size,D.size,Nat.mul_assoc 2,Nat.two_mul,Nat.add_assoc]
    rfl
  · have shiftOrder : A.Embeds (moved A (4*r+2)) c (shift (4*r+2)) :=
      ⟨id,fun _ _ z => z,rfl,fun _ => rfl,fun _ z => ⟨z,rfl⟩⟩
    exact (shiftOrder.trans S.order).trans H.order
  · intro z
    rw [H.mem,S.mem,shifted_mem]
    have none {y : Point} (e : OnBoard r (4*r+2) y) (h : y=shift (4*r+2) z) : False := by
      subst y
      have low := e.2
      change z.2+(4*r+2)<4*r+2 at low
      omega
    constructor
    · rintro ((t | t) | t)
      · exact t
      · exact False.elim (none (E.inside t) rfl)
      exact False.elim (none (D.inside t) rfl)
    exact fun z => .inl (.inl z)
  · intro z lz m
    have i : OnBoard r (4*r+2) z := ⟨by unfold Band at m; omega,lz⟩
    rw [H.mem,S.mem]
    by_cases a : family r z = 0
    · exact .inl (.inr (E.full z i m a))
    exact .inr (D.full z i m (by have := family_lt r z; omega))
  intro x y q a g
  exact H.kept (S.kept (shift_bond q) (away_shift a)) (away_shift g)

theorem clear {a : Nat} (t : Nat) (e : ¬ Ends (lm r a k) (le r a k) x y) :
    ¬ Ends (lm r a k) (le r a k) (shift t x) (shift t y) := by
  by_cases z : t=0
  · subst t
    exact e
  rintro (⟨g,_⟩|⟨_,g⟩)
  · have : x.2+t=0 := congrArg Prod.snd g; omega
  have : y.2+t=0 := congrArg Prod.snd g; omega

theorem Gain.trans (L : Gain r n k l t c A B) (R : Gain r (n+t) k l q c B C) :
    Gain r n k l (t+q) c A C := by
  refine ⟨by rw [← Nat.add_assoc]; exact R.ready,?_,?_,?_,?_,?_⟩
  · rw [R.size,L.size,Nat.mul_add _ t q,Nat.add_assoc]
  · have e := L.order.trans R.order
    simpa only [shift_add] using e
  · intro z
    rw [← shift_add,R.old,L.old]
  · intro z h m
    by_cases i : z.2<q
    · exact R.middle z i m
    let y := (z.1,z.2-q)
    have e : shift q y = z := Prod.ext rfl (show z.2-q+q=z.2 by omega)
    have j := L.middle y (show z.2-q<t by omega) m
    exact e ▸ (R.old y).2 j
  intro x y h u v
  rw [← shift_add,← shift_add]
  exact R.kept (L.kept h u v) (clear t u) (clear t v)

theorem gain (hr : 3≤r) (hk : k<r) (hl : l<r) (F : Ready r n k l c A)
    (q : Nat) : ∃ C, Gain r n k l ((4*r+2)*q) c A C := by
  induction q with
  | zero =>
    rw [Nat.mul_zero]
    refine ⟨A,F,by rw [Nat.mul_zero,Nat.add_zero],?_,fun _ => Iff.rfl,?_,?_⟩
    · exact ⟨id,fun _ _ h => h,rfl,fun _ => rfl,fun _ i => ⟨i,rfl⟩⟩
    · intro z h; omega
    intro x y e _ _
    exact e
  | succ q ih =>
    obtain ⟨B,H⟩ := ih
    obtain ⟨C,G⟩ := gain_one hr hk hl H.ready
    rw [Nat.mul_succ]
    exact ⟨C,H.trans G⟩

end Thin
