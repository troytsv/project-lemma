import Strategy
import Return

namespace EC5
variable {n : Nat}

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem first_one : Force true true (opening 1) := by
  apply force_sound (k:=1) .initial
  decide +kernel

theorem second_three : Force true false (opening 3) := by
  apply force_sound (k:=10) .initial
  decide +kernel

theorem second_four : Force true false (opening 4) := by
  apply force_sound (k:=20) .initial
  decide +kernel

theorem mutation : Force true false (opening 2) ∧ ¬Force false false (opening 2) := by
  exact ⟨second_two,fun h => changed_two.excludes h.safe⟩

/-- Same view, including the whole set of banned pegs, not just the last disk. -/
def same (v w : View n) : Bool :=
  v.started == w.started && v.last == w.last &&
  (List.finRange n).all (fun i => v.pos i == w.pos i) &&
  (List.finRange 3).all (fun x => v.ban x == w.ban x)

theorem same_iff (v w : View n) : same v w = true ↔ v = w := by
  cases v
  cases w
  simp only [same,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_finRange,true_implies]
  constructor
  · rintro ⟨⟨⟨h,g⟩,p⟩,b⟩
    cases h
    cases g
    cases funext p
    cases funext b
    rfl
  · intro h
    cases h
    simp

def walk (dest : View n) : View n → List (Move n) → Bool
  | v, [] => same v dest
  | v, a::as => (actions true v).contains a && walk dest (after v a) as

def Arrived (v : View n) := ∃ s, Reach true s ∧ view s = v

theorem walk_sound {s : State n} {dest : View n} {moves : List (Move n)}
    (r : Reach true s) (ok : walk dest (view s) moves = true) : Arrived dest := by
  induction moves generalizing s with
  | nil => exact ⟨s,r,(same_iff _ _).mp ok⟩
  | cons a rest ih =>
    simp only [walk,Bool.and_eq_true,List.contains_iff_mem] at ok
    apply ih (Reach.play r ((exact_moves r.coherent true a).mp ok.1))
    rw [step_view]
    exact ok.2

/-- Every legal move has a listed result, every listed result occurs, and
    there is at least one. This is a local check, independent of other rows. -/
def row (v : View n) (dst : List (View n)) : Bool :=
  let actual := (actions true v).map (after v)
  !actual.isEmpty && actual.all (fun w => dst.any (same w)) &&
    dst.all (fun w => actual.any (same w))

theorem row_sound {s : State n} {dst : List (View n)} (r : Reach true s)
    (ok : row (view s) dst = true) :
    (∃ a, legal true s a) ∧
    (∀ w, w ∈ dst ↔ ∃ a, legal true s a ∧ view (step s a) = w) := by
  simp only [row,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,List.any_eq_true,
    same_iff] at ok
  constructor
  · have h := ok.1.1
    cases e : actions true (view s) with
    | nil => simp [e] at h
    | cons a as =>
      exact ⟨a,(exact_moves r.coherent true a).mp (by rw [e]; exact List.mem_cons_self)⟩
  · intro w
    constructor
    · intro m
      obtain ⟨_,mem,rfl⟩ := ok.2 w m
      obtain ⟨a,u,b⟩ := List.mem_map.mp mem
      exact ⟨a,(exact_moves r.coherent true _).mp u,(step_view s a).trans b⟩
    · rintro ⟨a,u,rfl⟩
      have h := (exact_moves r.coherent true a).mpr u
      obtain ⟨w,m,e⟩ := ok.1.2 _ (List.mem_map.mpr ⟨a,h,rfl⟩)
      rwa [step_view,e]

theorem safe_guards (runs : Bool) : Guards (n:=n) runs (Safe runs) := by
  constructor
  · rintro s ⟨R,h,m⟩
    obtain ⟨a,l,u⟩ := h.1 s m
    exact ⟨a,l,R,h,u⟩
  · rintro s ⟨R,h,m⟩
    rcases h.2 s m with t|⟨e,f⟩
    · exact Or.inl t
    · exact Or.inr ⟨e,fun a l => ⟨R,h,f _ l⟩⟩

/-- This sample has only D children. We still need certificates for them. -/
theorem local_draw {s : State n} {dst : List (View n)} (r : Reach true s)
    (ok : row (view s) dst = true)
    (frontier : ∀ t, Reach true t → view t ∈ dst → Draw true t) : Draw true s := by
  obtain ⟨ex,h⟩ := row_sound r ok
  have next (a) (l : legal true s a) : Draw true (step s a) :=
    frontier _ (.play r l) ((h _).mpr ⟨a,l,rfl⟩)
  let R := fun b t => Safe true b t ∨ t = s
  have g : Guards true R := by
    constructor
    · intro t u
      rcases u with v|rfl
      · obtain ⟨a,l,p⟩ := (safe_guards true).1 _ v
        exact ⟨a,l,Or.inl p⟩
      · obtain ⟨a,l⟩ := ex
        exact ⟨a,l,Or.inl (next a l).2⟩
    · intro t u
      rcases u with v|rfl
      · rcases (safe_guards true).2 _ v with f|⟨e,p⟩
        · exact Or.inl f
        · exact Or.inr ⟨e,fun a l => Or.inl (p a l)⟩
      · exact Or.inr ⟨ex,fun a l => Or.inl (next a l).1⟩
  exact ⟨⟨R,g,Or.inr rfl⟩,⟨R,g,Or.inr rfl⟩⟩

end EC5
