module

public import Proof.Tally
public import Proof.PeelBox

@[expose] public section

namespace Thin.Fold

def Patch (A : Dot → Prop) (weight : Dot → Int) : Prop :=
  ∃ E : Dot → Dot → Prop,
    (∀ ⦃x y⦄, E x y → E y x) ∧
    (∀ ⦃x y⦄, E x y → A x ∧ A y ∧ ThinWrap.diag x y) ∧
    (∀ x, A x → Tally (E x) (2 - weight x)) ∧
    ∀ P : Dot → Prop, (∀ ⦃x y⦄, E x y → (P x ↔ P y)) →
      (∀ x, A x → 0 < weight x → P x) → ∀ x, A x → P x

def region (l h t p : Int) (z : Dot) :=
  l ≤ z.1 ∧ z.1 < h ∧ 0 ≤ z.2 ∧ z.2 < t ∧ (z.1+z.2)%2=p

/-- e faces the rightmost column and f the leftmost. Both apply at width one. -/
def tips (t : Int) (e f : Int → Int) (z : Dot) : Int :=
  (if z.2=t-1 then e z.1 else 0) + (if z.2=0 then f z.1 else 0)

namespace Patch
variable {A B : Dot → Prop} {f g : Dot → Int}

theorem same (W : Patch A f) (a : ∀ x, A x ↔ B x)
    (b : ∀ x, A x → f x = g x) : Patch B g := by
  obtain ⟨E,h,p,c,d⟩ := W
  have : A=B := funext fun x => propext (a x)
  subst B
  exact ⟨E,h,p,fun x hx => b x hx ▸ c x hx,
    fun P j s => d P j (fun x hx t => s x hx ((b x hx) ▸ t))⟩

theorem join [DecidablePred A] (V : Patch A f) (W : Patch B g) (sep : ∀ x, A x → B x → False) :
    Patch (fun x => A x ∨ B x) (fun x => if A x then f x else g x) := by
  obtain ⟨E,p,a,b,u⟩ := V
  obtain ⟨F,q,c,d,v⟩ := W
  refine ⟨fun x y => E x y ∨ F x y, fun _ _ e => e.imp (fun z => p z) (fun z => q z),?_,?_,?_⟩
  · rintro x y (e|e)
    · exact ⟨.inl (a e).1,.inl (a e).2.1,(a e).2.2⟩
    exact ⟨.inr (c e).1,.inr (c e).2.1,(c e).2.2⟩
  · rintro x (h|h)
    · exact (b x h).eqv (fun _ => ⟨.inl,fun e => e.elim id (fun l => (sep x h (c l).1).elim)⟩)
        (by simp [h])
    have n : ¬ A x := fun z => sep x z h
    exact (d x h).eqv (fun _ => ⟨.inr,fun e => e.elim (fun l => (n (a l).1).elim) id⟩) (by simp [n])
  intro P s t x h
  rcases h with h|h
  · exact u P (fun _ _ e => s (.inl e)) (fun y hy k => t y (.inl hy) (by simpa [hy])) x h
  exact v P (fun _ _ e => s (.inr e)) (fun y hy k => t y (.inr hy)
    (by simpa [show ¬ A y from fun z => sep y z hy])) x h

theorem singles (A : Dot → Prop) : Patch A (fun _ => 2) :=
  ⟨fun _ _ => False, fun _ _ h => h, fun _ _ h => h.elim,
    fun _ _ => Tally.zero (fun _ h => h), fun _ _ s x hx => s x hx (show (0:Int)<2 by decide)⟩

theorem rope {s t : Dot} (h : ThinWrap.Peel.Rope A s t) :
    Patch A (fun x => bit (x=s) + bit (x=t)) := by
  by_cases ne : s=t
  · subst t
    obtain ⟨E,r⟩ := h
    have e := r.constant (fun x => x=s) (by
      intro x y xy
      exact ⟨fun u => False.elim (r.last (u ▸ xy)),fun v => False.elim (r.first (v ▸ xy))⟩)
    apply (singles A).same (fun _ => Iff.rfl)
    intro x hx
    have eq := (e x hx).mpr rfl
    simp [bit,eq]
  obtain ⟨E,r⟩ := h.path ne
  refine ⟨E,fun _ _ e => r.symm e,fun _ _ e => r.valid e,?_,?_⟩
  · intro x hx
    by_cases a : x=s ∨ x=t
    · obtain ⟨u,b⟩ := r.one hx a
      refine (Tally.one u b).eqv (fun _ => Iff.rfl) ?_
      rcases a with rfl|rfl
      · simp [bit,ne]
      simp [bit,Ne.symm ne]
    have ns : x≠s := fun e => a (.inl e)
    have nt : x≠t := fun e => a (.inr e)
    obtain ⟨u,v,uv,b⟩ := r.two hx ns nt
    exact (Tally.double uv b).eqv (fun _ => Iff.rfl) (by simp [bit,ns,nt])
  intro P e tip
  exact r.connected P (fun _ _ edge => (e edge).mp) (tip s r.left (by simp [bit,ne]))

end Patch

end Thin.Fold
