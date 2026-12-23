module

public import Lemma028.ReflectionCore

@[expose] public section

namespace Reflection019.FiveLinear

@[ext] structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr, Inhabited

def Row.eval (r : Row) (g : Fin 4 → ℚ) : ℚ :=
  (r.a : ℚ) * g 0 + r.b * g 1 + r.c * g 2 + r.d * g 3

def Row.add (r s : Row) : Row := ⟨r.a+s.a, r.b+s.b, r.c+s.c, r.d+s.d⟩
def Row.smul (k : ℤ) (r : Row) : Row := ⟨k*r.a, k*r.b, k*r.c, k*r.d⟩
def Row.sub (r s : Row) : Row := r.add (s.smul (-1))
def Row.zero : Row := ⟨0,0,0,0⟩
def Row.coord (r : Row) : Fin 4 → ℤ := ![r.a,r.b,r.c,r.d]
def Row.dot (r s : Row) : ℤ := r.a*s.a + r.b*s.b + r.c*s.c + r.d*s.d

@[simp] theorem Row.eval_add (r s : Row) (g : Fin 4 → ℚ) :
    (r.add s).eval g = r.eval g + s.eval g := by
  simp [Row.add, Row.eval]; ring

@[simp] theorem Row.eval_smul (k : ℤ) (r : Row) (g : Fin 4 → ℚ) :
    (r.smul k).eval g = k * r.eval g := by
  simp [Row.smul, Row.eval]; ring

@[simp] theorem Row.eval_sub (r s : Row) (g : Fin 4 → ℚ) :
    (r.sub s).eval g = r.eval g - s.eval g := by
  simp [Row.sub]; ring

def nonnegative (r : Row) : Bool :=
  decide (0 ≤ r.a ∧ 0 ≤ r.b ∧ 0 ≤ r.c ∧ 0 ≤ r.d)

def oneSign (r : Row) : Bool :=
  (nonnegative r || nonnegative (r.smul (-1))) && decide (r ≠ Row.zero)

theorem Row.nonnegative_eval (r : Row) {g : Fin 4 → ℚ}
    (hg : ∀ i, 0 < g i) (hr : nonnegative r = true) (hn : r ≠ Row.zero) :
    0 < r.eval g := by
  rcases r with ⟨a,b,c,d⟩
  simp only [nonnegative, decide_eq_true_eq] at hr
  have h0 := hg 0
  have h1 := hg 1
  have h2 := hg 2
  have h3 := hg 3
  obtain ⟨ha,hb,hc,hd⟩ := hr
  have ha' : (0:ℚ) ≤ a := by exact_mod_cast ha
  have hb' : (0:ℚ) ≤ b := by exact_mod_cast hb
  have hc' : (0:ℚ) ≤ c := by exact_mod_cast hc
  have hd' : (0:ℚ) ≤ d := by exact_mod_cast hd
  have hsome : 0 < a ∨ 0 < b ∨ 0 < c ∨ 0 < d := by
    by_contra! h
    have : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by omega
    exact hn (by simp [Row.zero, this.1, this.2.1, this.2.2.1, this.2.2.2])
  rcases hsome with ha₀ | hb₀ | hc₀ | hd₀
  · have : (0:ℚ) < a := by exact_mod_cast ha₀
    dsimp [Row.eval]
    positivity
  · have : (0:ℚ) < b := by exact_mod_cast hb₀
    dsimp [Row.eval]
    positivity
  · have : (0:ℚ) < c := by exact_mod_cast hc₀
    dsimp [Row.eval]
    positivity
  · have : (0:ℚ) < d := by exact_mod_cast hd₀
    dsimp [Row.eval]
    positivity

theorem Row.oneSign_eval_ne_zero (r : Row) {g : Fin 4 → ℚ}
    (hg : ∀ i, 0 < g i) (hr : oneSign r = true) : r.eval g ≠ 0 := by
  simp only [oneSign, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    at hr
  intro h
  rcases hr.1 with hp | hp
  · exact (r.nonnegative_eval hg hp hr.2).ne' h
  · apply ((r.smul (-1)).nonnegative_eval hg hp ?_).ne'
    · simp [h]
    · rcases r with ⟨a,b,c,d⟩
      simpa [Row.smul, Row.zero] using hr.2

def minor (a b c d e f g h i : ℤ) : ℤ := a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

def normal (r s t : Row) : Row :=
  ⟨minor r.b r.c r.d s.b s.c s.d t.b t.c t.d,
   -minor r.a r.c r.d s.a s.c s.d t.a t.c t.d,
   minor r.a r.b r.d s.a s.b s.d t.a t.b t.d,
   -minor r.a r.b r.c s.a s.b s.c t.a t.b t.c⟩

def anti (r s : Row) (i : Fin 4) : Row :=
  (s.smul (r.coord i)).sub (r.smul (s.coord i))

theorem normal_proportional (r s t : Row) (g : Fin 4 → ℚ)
    (hr : r.eval g = 0) (hs : s.eval g = 0) (ht : t.eval g = 0)
    (hg : 0 < g 0) (hn : normal r s t ≠ Row.zero) :
    ∃ d : ℚ, d ≠ 0 ∧ ∀ i, g i = d * ((normal r s t).coord i : ℚ) := by
  have hb : ((normal r s t).a : ℚ) * g 1 = ((normal r s t).b : ℚ) * g 0 := by
    simp only [normal, minor, Int.cast_neg, Int.cast_add, Int.cast_sub, Int.cast_mul]
    simp only [Row.eval] at hr hs ht
    linear_combination ((s.c : ℚ)*t.d-s.d*t.c)*hr +
      ((r.d : ℚ)*t.c-r.c*t.d)*hs + ((r.c : ℚ)*s.d-r.d*s.c)*ht
  have hc : ((normal r s t).a : ℚ) * g 2 = ((normal r s t).c : ℚ) * g 0 := by
    simp only [normal, minor, Int.cast_add, Int.cast_sub, Int.cast_mul]
    simp only [Row.eval] at hr hs ht
    linear_combination ((s.d : ℚ)*t.b-s.b*t.d)*hr +
      ((r.b : ℚ)*t.d-r.d*t.b)*hs + ((r.d : ℚ)*s.b-r.b*s.d)*ht
  have hd : ((normal r s t).a : ℚ) * g 3 = ((normal r s t).d : ℚ) * g 0 := by
    simp only [normal, minor, Int.cast_neg, Int.cast_add, Int.cast_sub, Int.cast_mul]
    simp only [Row.eval] at hr hs ht
    linear_combination ((s.b : ℚ)*t.c-s.c*t.b)*hr +
      ((r.c : ℚ)*t.b-r.b*t.c)*hs + ((r.b : ℚ)*s.c-r.c*s.b)*ht
  let n := normal r s t
  change (n.a : ℚ) * g 1 = (n.b : ℚ) * g 0 at hb
  change (n.a : ℚ) * g 2 = (n.c : ℚ) * g 0 at hc
  change (n.a : ℚ) * g 3 = (n.d : ℚ) * g 0 at hd
  have hna : (n.a : ℚ) ≠ 0 := by
    intro h
    have hb' : (n.b : ℚ) = 0 := (mul_eq_zero.mp (by simpa [h] using hb.symm)).resolve_right hg.ne'
    have hc' : (n.c : ℚ) = 0 := (mul_eq_zero.mp (by simpa [h] using hc.symm)).resolve_right hg.ne'
    have hd' : (n.d : ℚ) = 0 := (mul_eq_zero.mp (by simpa [h] using hd.symm)).resolve_right hg.ne'
    apply hn
    change n = Row.zero
    ext
    · exact_mod_cast h
    · exact_mod_cast hb'
    · exact_mod_cast hc'
    · exact_mod_cast hd'
  refine ⟨g 0 / n.a, div_ne_zero hg.ne' hna, fun i => ?_⟩
  change g i = g 0 / (n.a : ℚ) * (n.coord i : ℚ)
  fin_cases i
  · change g 0 = g 0 / (n.a : ℚ) * n.a
    field_simp
  · change g 1 = g 0 / (n.a : ℚ) * n.b
    field_simp
    linear_combination hb
  · change g 2 = g 0 / (n.a : ℚ) * n.c
    field_simp
    linear_combination hc
  · change g 3 = g 0 / (n.a : ℚ) * n.d
    field_simp
    linear_combination hd

end Reflection019.FiveLinear
