import ReadFan
import CHookWin
import CCoveWin

namespace CheckCove
open JournalSix EvenCut Interval
variable {a c x : Nat}

theorem potential (s : Size a c)
    (w : goodAt a c (earlier a c) (freeGame a c) x) :
    x=c-4 ∨ x=a+c-5 ∨ x+7=2*a+c ∨ x+6=2*a+c := by
  have h := Current.Fan.five s
  have hook := Current.Hook.hook s
  have ridge := Current.Cove.ridge s
  have notch := Current.Cove.notch s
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
      exact refute w hook (.inr (by omega)) (by unfold D; omega)
    exact refute w (h.fanL x lo l k) (.inl (by omega)) (by unfold D; omega)
  by_cases hi : 2*a-3≤x
  · by_cases k : x=2*a+c-5
    · subst x
      exact refute w (flip hook) (.inl (by omega)) (by unfold D; omega)
    exact refute w (h.fanE x hi (by omega)) (.inl (by omega)) (by unfold D; omega)
  by_cases m : x=a-3
  · subst x
    exact refute w (ridge 2 (by omega) (by omega) rfl) (.inr (by omega)) (by unfold D; omega)
  by_cases n : x<a
  · have g := notch (a-x) (by omega) (by omega)
    rw [show a-(a-x)=x by omega] at g
    exact refute w g (.inr (by omega)) (by unfold D; omega)
  by_cases z : x=a
  · subst x; exact (recursion.mp w.2).1 (immediate s)
  by_cases even : (x-a)%2=0
  · have g := flip (ridge (x-a) (by omega) (by omega) even)
    rw [show a+(x-a)=x by omega] at g
    exact refute w g (.inr (by omega)) (by unfold D; omega)
  have g := h.fanW (x-a+1) (by omega) (by omega) (by omega)
  rw [show a+(x-a+1)-1=x by omega] at g
  exact refute w g (.inl (by omega)) (by unfold D; omega)


theorem four (s : Size a c) (win : opening a c x) :
    x+4*c+1=15*a ∨ x+4*c+2=16*a ∨ x+4*c+4=17*a ∨ x+4*c+3=17*a := by
  have := s.offset
  obtain ⟨j,b,g⟩ := (Isle.reduceFinal s).mp win
  have := potential s g
  omega

theorem raw : ∀ a c : Nat, 8≤c → 4*c≤a+2 → a%2=0 → c%2=0 →
    ∀ x : Nat, (0<x ∧ (∃ L : List Nat, L.sum=x ∧ ∀ g∈L, a≤g ∧ g≤2*a-c) ∧
       Physical.Lost a c (fun y=> (0<y ∧ Physical.Sum a c y) ∧ (y<x ∨
         ¬∃ M : List Nat, M.sum=y-x ∧ ∀ d∈M, a≤d ∧ d≤2*a-c))) →
       x+4*c+1=15*a ∨ x+4*c+2=16*a ∨ x+4*c+4=17*a ∨ x+4*c+3=17*a := by
  intro a c lo w ea ep x h
  rw [←and_assoc] at h
  exact four ⟨lo,w,ea,ep⟩ ((Physical.equiv (by omega)).mpr h)

#print axioms potential
#print axioms four
#print axioms raw
end CheckCove
