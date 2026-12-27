import WBayReach
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

def wet (f : Feed) : Feed := fun d=>f d && !high d.d
def boil (f : Feed) : Feed := fun d=>f d && !high d.d && !(d.d.ahead 4)
def missing (f : Feed) (w : List Tile) := ∃ d∈w, middle d.d=true ∧ f d=false
def extra (f : Feed) (w : List Tile) := ∃ d∈w, high d.d=true ∧ f d=true

def forced (f : Feed) (w : List Tile) (y : Nat) :=
  ∃ v d l, w=v++d::l ∧ middle d.d=true ∧ f d=true ∧
    run (boil f) l (hop d.t false (run (wet f) v y))=1

def safe (s : Token) (w : List Tile) (f : Feed) :=
  run f w s.x=1 → if s.on then run (boil f) w s.y ≠ 1 else
   (¬((s.gone=true ∨ missing f w) ∧ (s.live=true ∨ extra f w))) ∧ ¬forced f w s.y

variable {w : List Tile} {f : Feed} {p : Gate} {d : Tile} {s : Token}

theorem forcedHead : forced f (d::w) y ↔
    (middle d.d=true ∧ f d=true ∧ run (boil f) w (hop d.t false y)=1) ∨
    forced f w (hop d.t (wet f d) y) := by
  constructor
  · rintro ⟨v,e,l,h,a,b,r⟩
    cases v with
    | nil => cases h; exact .inl ⟨a,b,r⟩
    | cons j v =>
      simp only [List.cons_append,List.cons.injEq] at h
      obtain ⟨rfl,g⟩ := h
      exact .inr ⟨v,e,l,g,a,b,r⟩
  rintro (⟨a,b,r⟩|⟨v,e,l,g,a,b,r⟩)
  · exact ⟨[],d,w,rfl,a,b,r⟩
  exact ⟨d::v,e,l,by rw [List.cons_append,g],a,b,r⟩

theorem safeStep (u : safe (s.step d.t d.d (f d)) w f)
    (e : s.on=false → middle d.d=true → f d=true → safe (s.fire d.t) w f) :
    safe s (d::w) f := by
  intro z
  rw [run] at z
  have m := u z
  cases h : s.on
  · rw [ite_eq_right (by decide)]
    simp only [Token.step,h,Bool.false_and,Bool.not_false,Bool.true_and,Bool.and_true,
      Bool.false_eq_true,↓reduceIte,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at m
    constructor
    · intro r
      apply m.1
      simpa only [missing,extra,List.mem_cons,or_and_right,exists_or,exists_eq_left,
        or_assoc] using r
    rw [forcedHead]
    rintro (⟨l,k,r⟩|g)
    · rw [k] at z
      exact e h l k z r
    exact m.2 g
  rw [ite_eq_left (Eq.refl true),run]
  simpa only [Token.step,h,↓reduceIte,Bool.true_and,boil] using m

theorem Bounds.zero (v : Bounds p w) (g : fits f) : run f w 0=0 := by
  induction v with
  | stop => rfl
  | @next p l r t w c _ _ ih => rw [run,(c (f t)).1,ih _ (g t)]

theorem boilFit (g : fits f) : fits (boil f) := by
  intro i h
  have k : high i.d=false := by
    simp only [high,decide_eq_false_iff_not]
    rintro (q|q|q) <;> rw [q] at h <;> contradiction
  simp [boil,k,Role.ahead,h,g i h]

theorem safeEnd (g : finishGate p=true) (u : i<p.n) : safe (p.read i) [] f := by
  intro m
  rw [run] at m
  have y := fromEach g u
  cases h : (p.read i).on <;> simp [h,m,missing,extra,forced,run] at y ⊢ <;> grind only

end
end Current.Wide.Bay

