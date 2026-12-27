module

public import Init

@[expose] public section

namespace Thin.Fold

abbrev Dot := Int × Int

/-- Count a predicate by a bijection with an initial interval. -/
def Tally {α : Type} (P : α → Prop) (n : Int) : Prop :=
  0 ≤ n ∧ ∃ f : Int → α,
    (∀ i, 0 ≤ i → i < n → P (f i)) ∧
    (∀ i j, 0 ≤ i → i < n → 0 ≤ j → j < n → f i = f j → i = j) ∧
    (∀ x, P x → ∃ i, 0 ≤ i ∧ i < n ∧ f i = x)

namespace Tally
variable {α β : Type} {P Q : α → Prop} {n m : Int}

theorem eqv (a : Tally P n) (b : ∀ i, P i ↔ Q i) (e : n=m) : Tally Q m := by
  have u : P=Q := funext (fun i => propext (b i))
  rwa [← u, ← e]

theorem zero [Inhabited α] (h : ∀ x, ¬P x) : Tally P 0 :=
  ⟨by decide, fun _ => default, fun _ _ _ => False.elim (by omega),
    fun _ _ _ _ _ _ _ => by omega, fun x p => False.elim (h x p)⟩

theorem one (x : α) (h : ∀ y, P y ↔ y=x) : Tally P 1 :=
  ⟨by decide,fun _ => x,fun _ _ _ => (h x).mpr rfl,fun _ _ _ _ _ _ _ => by omega,
    fun y p => ⟨0,by decide,by decide,((h y).mp p).symm⟩⟩

theorem add (a : Tally P n) (b : Tally Q m) (apart : ∀ x, P x → Q x → False) :
    Tally (fun x => P x ∨ Q x) (n+m) := by
  obtain ⟨hn,f,fp,fi,fs⟩ := a
  obtain ⟨hm,g,gq,gi,gs⟩ := b
  refine ⟨by omega,fun i => if i<n then f i else g (i-n),?_,?_,?_⟩
  · intro i hi t
    dsimp only
    split
    · exact .inl (fp i hi (by omega))
    exact .inr (gq _ (by omega) (by omega))
  · intro i j a b c d h
    dsimp only at h
    split at h <;> split at h
    · exact fi _ _ a (by omega) c (by omega) h
    · exact False.elim (apart _ (h ▸ fp i a (by omega)) (gq (j-n) (by omega) (by omega)))
    · exact False.elim (apart _ (fp j c (by omega)) (h ▸ gq (i-n) (by omega) (by omega)))
    have := gi _ _ (by omega) (by omega) (by omega) (by omega) h
    omega
  · intro x hx
    dsimp only
    rcases hx with h|h
    · obtain ⟨i,u,v,e⟩ := fs x h
      exact ⟨i,u,by omega,by rw [ite_eq_left v,e]⟩
    obtain ⟨i,u,v,e⟩ := gs x h
    exact ⟨i+n,by omega,by omega,by rw [ite_eq_right (by omega),Int.add_sub_cancel,e]⟩

theorem double {x y : α} (ne : x≠y) (h : ∀ z, P z ↔ z=x ∨ z=y) : Tally P 2 := by
  have a := one (P:=fun z => z=x) x (fun _ => Iff.rfl)
  have b := one (P:=fun z => z=y) y (fun _ => Iff.rfl)
  exact (a.add b (fun _ ex ey => ne (ex.symm.trans ey))).eqv (fun z => (h z).symm) rfl

theorem pair (a : Tally P 2) : ∃ x y, x≠y ∧ ∀ z, P z ↔ z=x ∨ z=y := by
  obtain ⟨_,f,h,i,s⟩ := a
  refine ⟨f 0,f 1,fun e => absurd (i 0 1 (by decide) (by decide) (by decide) (by decide) e) (by decide),?_⟩
  intro z
  constructor
  · intro p
    obtain ⟨j,b,c,rfl⟩ := s z p
    rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
    · exact .inl rfl
    exact .inr rfl
  rintro (rfl|rfl) <;> exact h _ (by decide) (by decide)

theorem map (a : Tally P n) {R : β → Prop} (f : α → β)
    (to : ∀ x, P x → R (f x))
    (inj : ∀ x y, P x → P y → f x = f y → x=y)
    (onto : ∀ y, R y → ∃ x, P x ∧ f x = y) : Tally R n := by
  obtain ⟨b,g,h,i,s⟩ := a
  refine ⟨b,fun j => f (g j),fun _ u v => to _ (h _ u v),
    fun _ _ l m u v e => i _ _ l m u v (inj _ _ (h _ l m) (h _ u v) e),?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := onto y hy
  obtain ⟨j,l,u,rfl⟩ := s x hx
  exact ⟨j,l,u,rfl⟩

theorem pos (a : Tally P n) {x : α} (hx : P x) : 0<n := by
  obtain ⟨_,_,_,_,s⟩ := a
  obtain ⟨_,u,v,_⟩ := s x hx
  omega

end Tally

def bit (P : Prop) [Decidable P] : Int := if P then 1 else 0

theorem Tally.flag {α : Type} [Inhabited α] {P : α → Prop} {B : Prop} [Decidable B]
    (x : α) (h : ∀ y, P y ↔ B ∧ y=x) : Tally P (bit B) := by
  by_cases b : B
  · rw [bit,ite_eq_left b]
    exact .one x (fun y => (h y).trans (and_iff_right b))
  rw [bit,ite_eq_right b]
  exact .zero fun y u => b ((h y).mp u).1

end Thin.Fold
