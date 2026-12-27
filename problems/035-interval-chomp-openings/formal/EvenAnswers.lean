import EvenGuard
import Candidates

namespace EvenCut
open Interval JournalSix
noncomputable section

def afterTwo (a c u v : Nat) :=
  Loss a c (earlier a c) (duo a c (freeGame a c) u v)

/-- Obligations at the targets of the seven finite games. The last games
    only have to evaluate particular remainders. Their attacks are not
    assumed to be legal or exhaustive. X_0 is coordinate 0. -/
structure Tests (a c : Nat) : Prop where
  columns : Loss a c (earlier a c) (cut a c (freeGame a c) (c-4))
  fanX : ∀ x, x+4<c → ¬Loss a c (earlier a c) (cut a c (freeGame a c) x)
  fanL : ∀ x, c-4<x → x<a+4-2*c → x≠c-2 → afterTwo a c x 0
  fanW : ∀ j, 2≤j → j+6≤c → j%2=0 → afterTwo a c (a+j-1) j
  fanE : ∀ x, 2*a-3≤x → x+8≤2*a+c → afterTwo a c x (c-7)
  hook : afterTwo a c (c-2) (2*a+c-5)
  ridge : ∀ j, 2≤j → j+6≤c → j%2=0 → afterTwo a c (a-3) (a+j)
  notch : ∀ t, 1≤t → t≤2 → afterTwo a c (a-t) (3*a+1-c-t)
  last : Loss a c (earlier a c) (cut a c (freeGame a c) (a+c-5))
  late : ∀ x, 2*a+c-7≤x → x≤2*a+c-6 → afterTwo a c x (2*a-c-1)

variable {a c x y : Nat}

theorem flip (h : afterTwo a c x y) : afterTwo a c y x := by
  have eq : duo a c (freeGame a c) y x=duo a c (freeGame a c) x y := by
    funext z
    apply propext
    rw [duo_eq,duo_eq]
    unfold Gone
    rw [or_comm]
  unfold afterTwo; rw [eq]; exact h

theorem refute (w : goodAt a c (earlier a c) (freeGame a c) x)
    (p : afterTwo a c x y) (h : freeGame a c y) (d : ¬D a c x y) : False :=
  (recursion.mp w.2).2 ⟨y,⟨h,d⟩,p⟩

theorem immediate (s : Size a c) :
    earlier a c (cut a c (freeGame a c) a) := by
  have := s.wide; have := s.offset
  refine ⟨1,by omega,by omega,?_,?_,?_⟩
  · rw [popfull (by intro z i j; unfold cut freeGame hole D; omega)]
    omega
  · rw [pop0 (by intro z i j u; exact u.2 (.inl (by omega)))]
  · rw [popfull (by intro z i j; unfold cut freeGame hole D; omega),
       bit1 (by unfold cut freeGame hole D; omega)]

theorem potential (s : Size a c) (h : Tests a c)
    (w : goodAt a c (earlier a c) (freeGame a c) x) :
    x=c-4 ∨ x=a+c-5 ∨ x+7=2*a+c ∨ x+6=2*a+c := by
  have := s.wide; have := s.offset; have := s.cEven
  have p := w.1; unfold freeGame hole at p
  by_cases win : x=c-4
  · exact .inl win
  have lo : c-4<x := by
    apply Classical.byContradiction
    intro small
    exact h.fanX x (by omega) w.2
  have ne : ¬ D a c (c-4) x :=
    fun d => Rim.dominates (by omega) d lo ⟨.inl (by omega),h.columns⟩ w
  unfold D at ne
  by_cases result : x=a+c-5 ∨ x+7=2*a+c ∨ x+6=2*a+c
  · exact .inr result
  exfalso
  by_cases l : x<a+4-2*c
  · by_cases k : x=c-2
    · subst x
      exact refute w h.hook (.inr (by omega)) (by unfold D; omega)
    exact refute w (h.fanL x lo l k) (.inl (by omega)) (by unfold D; omega)
  by_cases hi : 2*a-3≤x
  · by_cases k : x=2*a+c-5
    · subst x
      exact refute w (flip h.hook) (.inl (by omega)) (by unfold D; omega)
    exact refute w (h.fanE x hi (by omega)) (.inl (by omega)) (by unfold D; omega)
  by_cases m : x=a-3
  · subst x
    exact refute w (h.ridge 2 (by omega) (by omega) rfl) (.inr (by omega)) (by unfold D; omega)
  by_cases n : x<a
  · have g := h.notch (a-x) (by omega) (by omega)
    rw [show a-(a-x)=x by omega] at g
    exact refute w g (.inr (by omega)) (by unfold D; omega)
  by_cases z : x=a
  · subst x; exact (recursion.mp w.2).1 (immediate s)
  by_cases even : (x-a)%2=0
  · have g := flip (h.ridge (x-a) (by omega) (by omega) even)
    rw [show a+(x-a)=x by omega] at g
    exact refute w g (.inr (by omega)) (by unfold D; omega)
  have g := h.fanW (x-a+1) (by omega) (by omega) (by omega)
  rw [show a+(x-a+1)-1=x by omega] at g
  exact refute w g (.inl (by omega)) (by unfold D; omega)

theorem exactList (s : Size a c) (h : Tests a c) :
    goodAt a c (earlier a c) (freeGame a c) x ↔ x=c-4 ∨ x=a+c-5 := by
  have := s.wide; have := s.offset
  constructor
  · intro w
    rcases potential s h w with l|l|l
    · exact .inl l
    · exact .inr l
    exact False.elim (refute w (h.late x (by omega) (by omega)) (.inr (by omega))
      (by unfold D; omega))
  rintro (rfl|rfl)
  · exact ⟨.inl (by omega),h.columns⟩
  · exact ⟨.inr (by omega),h.last⟩

theorem complete (s : Size a c) (w : Guards a c) (h : Tests a c) (x : Nat) :
    opening a c x ↔ forecast a c x := by
  have := s.wide; have := s.offset; have := s.aEven; have := s.cEven
  rw [transfer s w]
  unfold forecast
  constructor
  · rintro ⟨t,f,g⟩
    have z := (exactList s h).mp g
    omega
  intro f
  by_cases k : x+4*c+1=15*a
  · exact ⟨c-4,by omega,(exactList s h).mpr (.inl rfl)⟩
  exact ⟨a+c-5,by omega,(exactList s h).mpr (.inr rfl)⟩

#print axioms immediate
#print axioms potential
#print axioms exactList
#print axioms complete
end
end EvenCut
