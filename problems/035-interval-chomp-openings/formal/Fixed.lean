import RegionCount

namespace Fixed
open JournalSix Interval

def Hit (a c x y : Nat) : Prop := ∃ d, S a c d ∧ y=x+d
def Erased (a c x z y : Nat) : Prop := Hit a c x y ∨ Hit a c z y

structure Matching (P : Board) (f : Nat → Nat) : Prop where
  mate : ∀ x, P x → P (f x)
  invol : ∀ x, P x → f (f x)=x
  apart : ∀ x, P x → f x≠x

structure Fixed (a c : Nat) (P : Board) (f : Nat → Nat)  : Prop extends Matching P f where
  legal : ∀ x, P x → ¬Hit a c x (f x)
  whole : ∀ x y, P x → P y → Erased a c x (f x) y → Erased a c x (f x) (f y)

def available (a c : Nat) (P : Board) := ∃ f, Fixed a c P f

variable {P Q : Board} {a c x y l r : Nat} {f : Nat → Nat}

theorem Matching.rest (p : Matching P f) (sub : ∀ z, Q z → P z)
    (stable : ∀ z, Q z → Q (f z)) : Matching Q f :=
  ⟨stable,fun z h => p.invol z (sub z h),fun z h => p.apart z (sub z h)⟩

theorem Matching.erase (p : Matching P f) (u : P x) :
    Matching (fun z => P z ∧ z≠x ∧ z≠f x) f := by
  apply p.rest (fun _ t => t.1)
  rintro z ⟨v,d,e⟩
  exact ⟨p.mate _ v,fun t => e (by rw [← t,p.invol _ v]),
    fun t => d (by simpa [p.invol _ v,p.invol _ u] using congrArg f t)⟩

theorem Matching.parity (p : Matching P f) (bound : ∀ z, P z → l≤z ∧ z<r) :
    pop P l r % 2 = 0 := by
  classical
  induction he : pop P l r using Nat.strongRecOn generalizing P with
  | ind n ih =>
    by_cases b : ∃ z, P z
    · obtain ⟨z,h⟩ := b
      have t := bound z h
      have t' := bound _ (p.mate z h)
      have x := popDrop (Q:=fun w => P w ∧ w≠z) t.1 t.2 h (fun _ _ _ => .rfl)
      have y := popDrop (Q:=fun w => P w ∧ w≠z ∧ w≠f z) t'.1 t'.2
        (P:=fun w => P w ∧ w≠z) ⟨p.mate z h,p.apart z h⟩
        (fun _ _ _ => and_assoc.symm)
      have g := ih _ (by rw [← he,← x,← y]; omega) (p.erase h)
        (fun w v => bound w v.1) rfl
      omega
    · rw [pop0 (fun z _ _ t => b ⟨z,t⟩)] at he
      omega

def seg (l r z : Nat) := l≤z ∧ z<r

theorem even (p : Matching (seg l r) f) : (r-l)%2=0 := by
  have q := p.parity (l:=l) (r:=r) (fun _ u => u)
  rwa [popfull (fun z u v => show seg l r z from ⟨u,v⟩)] at q

theorem Fixed.restrict (p : Fixed a c P f) (sub : ∀ z, Q z → P z)
    (stable : ∀ z, Q z → Q (f z)) : Fixed a c Q f :=
  ⟨p.toMatching.rest sub stable,fun x h => p.legal x (sub x h),
    fun x y h g => p.whole x y (sub x h) (sub y g)⟩

def floor (a c : Nat) (P : Board) (x : Nat) : Prop :=
  P x ∧ ∀ y, P y → Hit a c y x → y=x

theorem Fixed.bottom (p : Fixed a c P f) : Fixed a c (floor a c P) f := by
  apply p.restrict (fun _ h => h.1)
  rintro x ⟨hx,u⟩
  refine ⟨p.mate _ hx,?_⟩
  intro y hy hit
  have pair := p.whole y (f x) hy (p.mate _ hx) (.inl hit)
  rw [p.invol x hx] at pair
  rcases pair with b|b
  · exact False.elim (p.legal _ hx ((u y hy b) ▸ hit))
  have e := u _ (p.mate y hy) b
  rw [← e,p.invol y hy]

theorem Fixed.minus (p : Fixed a c P f) (q : Matching Q f) :
    Fixed a c (fun x => P x ∧ ¬Q x) f := by
  apply p.restrict (fun _ h => h.1)
  rintro x ⟨hx,v⟩
  exact ⟨p.mate x hx,fun t => v (by simpa [p.invol _ hx] using q.mate _ t)⟩

theorem Fixed.after (p : Fixed a c P f) (h : P x) :
    Fixed a c (remaining a c (remaining a c P x) (f x)) f := by
  apply p.restrict (fun _ t => t.1.1)
  rintro z ⟨⟨u,e⟩,d⟩
  have g : ¬Erased a c x (f x) (f z) := by
    intro t
    have v := p.whole _ _ h (p.mate _ u) t
    rw [p.invol _ u] at v
    exact v.elim e d
  exact ⟨⟨p.mate z u,fun t => g (.inl t)⟩,fun t => g (.inr t)⟩

end Fixed
