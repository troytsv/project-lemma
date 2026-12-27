import General

namespace Interval
open JournalSix

abbrev Board := Nat → Prop
abbrev Pair := Nat → Nat → Prop
variable {a c : Nat} {P Q : Board} {x y : Nat}

theorem exclusive {i : Turn} (w : Wins a c i P) :
    ¬ Wins a c (match i with | .A => .B | .B => .A) P := by
  induction w with
  | choose x hx nz v ih =>
    intro r
    cases r with
    | answer _ f => exact ih (f x hx nz)
  | answer _ _ ih =>
    intro r
    cases r with
    | choose x h n v => exact ih x h n v

def D (a c x y : Nat) : Prop :=
  x=y ∨ (x+a ≤ y ∧ y+c ≤ x+2*a) ∨ x+2*a ≤ y

def cut (a c : Nat) (P : Board) (x y : Nat) : Prop := P y ∧ ¬ D a c x y

def duo (a c : Nat) (P : Board) (x y : Nat) : Board := cut a c (cut a c P x) y

def Region (a c : Nat) : Prop := 0<c ∧ c<a ∧ 2*c≤a+1

theorem member (r : Region a c) (z : Nat) :
    S a c z ↔ z=0 ∨ (a≤z ∧ z+c≤2*a) ∨ 2*a≤z := by
  rcases r with ⟨hc,h,ha⟩
  constructor
  · intro t
    induction t with
    | empty => exact .inl rfl
    | append _ _ _ ih => omega
  · intro h0
    induction z using Nat.strongRecOn with
    | ind z ih =>
      have gen : ∀ g, a≤g → g+c≤2*a → S a c g :=
        fun g u v => Nat.zero_add g ▸ S.append S.empty u v
      rcases h0 with e|⟨lo,hi⟩|hi
      · exact e.symm ▸ S.empty
      · exact gen z lo hi
      by_cases h3 : 3*a ≤ z
      · have t := S.append (ih (z-a) (by omega) (by omega)) (Nat.le_refl a) (by omega)
        rwa [Nat.sub_add_cancel (by omega)] at t
      by_cases h2 : z+c ≤ 3*a
      · have t := S.append (gen (z-a) (by omega) (by omega)) (Nat.le_refl a) (by omega)
        rwa [Nat.sub_add_cancel (by omega)] at t
      · have t := S.append (gen (z-(2*a-c)) (by omega) (by omega))
          (g:=2*a-c) (by omega) (by omega)
        rwa [Nat.sub_add_cancel (by omega)] at t

theorem del (r : Region a c) : remaining a c P x = cut a c P x := by
  funext z
  apply propext
  refine and_congr_right (fun _ => not_congr ?_)
  constructor
  · rintro ⟨d,hd,h⟩
    rw [member r] at hd
    unfold D
    omega
  · intro w
    unfold D at w
    exact ⟨z-x,(member r _).mpr (by omega),by omega⟩

theorem clash (r : Region a c) (hx : opening a c x)
    (lt : x<y) (hit : D a c x y) : ¬ opening a c y := by
  rintro ⟨_,_,wy⟩
  rcases hx with ⟨sx,nx,wx⟩
  rw [del r] at wx wy
  have eq : cut a c (cut a c (S a c) y) x = cut a c (S a c) x := by
    funext z
    apply propext
    unfold cut
    refine ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,?_⟩,t.2⟩⟩
    intro v
    apply t.2
    unfold D at *
    omega
  have h : Wins a c .A (cut a c (S a c) y) := by
    refine .choose x ⟨sx,?_⟩ nx ?_
    · unfold D; omega
    · rwa [del r,eq]
  exact exclusive h wy

noncomputable def count (P : Board) (n : Nat) : Nat := by
  classical
  exact Nat.rec 0 (fun i k => if P i then k+1 else k) n

theorem size_down (sub : ∀ i, Q i → P i) (hx : P x) (nx : ¬Q x)
    (n : Nat) (hn : x<n) : count Q n < count P n := by
  classical
  suffices e : count Q n ≤ count P n ∧ (x<n → count Q n < count P n) from e.2 hn
  clear hn
  induction n with
  | zero => exact ⟨Nat.le_refl _,fun h => absurd h (Nat.not_lt_zero _)⟩
  | succ i ih =>
    have step : ∀ H, count H (i+1) = if H i then count H i + 1 else count H i := by
      intro H
      rfl
    rw [step,step]
    by_cases hi : i=x
    · subst i
      simp only [nx, hx, ↓reduceIte]
      omega
    · have v := sub i
      split <;> split <;> first | omega | exact False.elim (by apply ‹¬P i›; exact v ‹Q i›)

theorem defend (r : Region a c) (I : Board → Prop)
    (step : ∀ Q, I Q → ∀ u, Q u → u≠0 →
      ∃ v, cut a c Q u v ∧ v≠0 ∧ (I (duo a c Q u v) ∨ Wins a c .B (duo a c Q u v)))
    (n : Nat) (h : ∀ i, P i → i<n) (hz : P 0) (g : I P) :
    Wins a c .B P := by
  induction hsize : count P n using Nat.strongRecOn generalizing P with
  | ind i ih =>
    apply Wins.answer hz
    intro u hu nu
    obtain ⟨v,hv,nv,b⟩ := step P g u hu nu
    rw [del r]
    refine .choose v hv nv ?_
    rw [del r]
    rcases b with vgood|solved
    · have m : ∀ j, duo a c P u v j → P j := fun _ e => e.1.1
      have gone : ¬duo a c P u v u := fun e => e.1.2 (.inl rfl)
      exact ih _ (hsize ▸ size_down m hu gone n (h u hu))
        (fun j e => h j (m j e)) ⟨⟨hz, by unfold D; omega⟩, by unfold D; omega⟩ vgood rfl
    · exact solved

end Interval
