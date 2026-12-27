module

public import Proof.Beat

@[expose] public section

namespace Thin.Fold

/-- An end of a path in the unpaired strip can go to the same level,
    or one level backwards or forwards. The rail occupies the remaining
    places. c i counts the unpaired earlier ends modulo two, including
    the top flag. -/
structure Door (r : Int) where
  p : Int
  u : Int
  v : Int
  e : Int → Int
  c : Int → Int
  tall : 6≤r
  data : Meter r p u v e
  start : c 0=u
  stop : c (r+1)=v
  bits : ∀ i, 0≤c i ∧ c i≤1
  tick : ∀ i, 0≤i → i≤r → c (i+1)=(c i+e i)%2

namespace Door

variable {r : Int} (T : Door r)

/-- Incoming translated channel. -/
def back (i : Int) := bit (0<i ∧ i≤r ∧ T.c i=1 ∧ 0<T.e i)

/-- Outgoing translated channel. At a flagged bottom this also serves
    an end at the penultimate level. -/
def next (i : Int) := bit (0≤i ∧ i<r ∧ 0<T.e i ∧
  ((T.c i=0 ∧ T.e i=2) ∨ (i=r-1 ∧ T.v=1)))

/-- Same-level channel. -/
def main (i : Int) := if 0≤i ∧ i≤r then T.e i - T.back i - T.next i else 0

/-- Stranded pair. Put the main channel between the two rail marks and
    require the two crossed links with their neighbour. -/
def bend (i : Int) := bit (0≤i ∧ i<r ∧ (i+1)%2=T.p ∧ T.c (i+1)=1 ∧ T.e (i+1)=0)

/-- The vertical slots before compulsory and optional crossings. -/
def bar (i : Int) := bit (0≤i ∧ i<r ∧
  (i%2≠T.p ∨ T.e i=T.c i ∨ (i=r-1 ∧ T.v=1)))

def spend (i : Int) := T.main i + T.back (i+1) + T.next (i-1) + T.bend i + T.bend (i-1)

theorem limits (i : Int) :
    0≤T.back i ∧ T.back i≤1 ∧ 0≤T.next i ∧ T.next i≤1 ∧
    0≤T.bend i ∧ T.bend i≤1 ∧ 0≤T.bar i ∧ T.bar i≤1 := by
  simp only [back,next,bend,bar,bit]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> split <;> omega

theorem amount (i : Int) : 0≤T.main i ∧ T.main i≤1 := by
  unfold main
  split
  · next h =>
    have := T.data.value i h.1 h.2
    have := T.bits i
    have tall := T.tall
    have h0 : i=0 → T.c i=1 → T.e i≤1 := by
      rintro rfl e
      have l := T.data.clear (T.start.symm.trans e)
      by_cases eq : T.p=0
      · rw [eq] at l; omega
      omega
    have hr : i=r → T.v=0 → T.e i≤1 := by
      rintro rfl e
      exact T.data.tame e
    have step := T.tick i h.1 h.2
    have end' : i=r → T.c (i+1)=T.v := by intro e; rw [e,T.stop]
    have := T.data.bot
    have := T.data.bot'
    have before : i=r-1 → 0<T.e i → T.c (i+1)=T.v := by
      intro eq _
      rw [show i+1=r by omega]
      have := T.tick r (by omega) (by omega)
      have := T.stop
      have := T.data.value r (by omega) (by omega)
      have := T.bits r
      omega
    unfold back next bit
    split <;> split <;> omega
  omega

theorem quota {i : Int} (l : 0≤i) (h : i≤r) :
    T.main i + T.back i + T.next i = T.e i := by
  unfold main; rw [ite_eq_left ⟨l,h⟩]; omega

theorem main_ok {i : Int} (h : T.main i = 1) :
    0≤i ∧ i≤r ∧ i%2=T.p ∧ 0<T.e i := by
  have := T.limits i
  unfold main at h
  split at h
  · next t =>
    have := T.data.value i t.1 t.2
    omega
  omega

theorem back_ok {i : Int} (h : T.back i = 1) :
    0<i ∧ i≤r ∧ i%2=T.p ∧ 0<T.e i ∧ T.c i=1 := by
  unfold back bit at h
  split at h
  · next t =>
    have := T.data.value i (by omega) t.2.1
    omega
  omega

theorem next_ok {i : Int} (h : T.next i = 1) :
    0≤i ∧ i<r ∧ i%2=T.p ∧ 0<T.e i := by
  unfold next bit at h
  split at h
  · next t =>
    have := T.data.value i t.1 (by omega)
    omega
  omega

theorem topEnd (h : T.u=1) : T.bar 0=1 := by
  have := T.tall
  have e := T.data.clear h
  have := T.start
  unfold bar bit
  by_cases b : T.p=0
  · rw [b] at e; split <;> omega
  split <;> omega

theorem bottomEnd (h : T.v=1) : T.bar (r-1)=1 := by
  have := T.tall
  unfold bar bit; split <;> omega

theorem terminal (l : T.v=1) : 1≤T.e (r-(r-T.p)%2) := T.data.last l

theorem noTurn : T.bend 0=0 ∧ T.bend 1=0 ∧ T.bend (r-1)=0 := by
  have pp := T.data.low
  have pd := T.data.high
  have lu := T.data.top
  have hu := T.data.top'
  have lw := T.data.bot
  have hw := T.data.bot'
  have hr := T.tall
  have s := T.data.first
  have t := T.start
  have end' := T.stop
  have w := T.tick 0 (by decide) (by omega)
  have x := T.tick 1 (by decide) (by omega)
  have y := T.tick r (by omega) (by omega)
  have e := T.data.value 1 (by decide) (by omega)
  unfold bend bit
  rw [show (0:Int)+1=1 by decide, show (1:Int)+1=2 by decide,show r-1+1=r by omega]
  refine ⟨?_,?_,?_⟩
  · split
    · have g : T.p=1 := by omega
      rw [g] at s; omega
    rfl
  · split
    · have g : T.p=0 := by omega
      have := T.bits 1
      rw [show (0:Int)+1=1 by decide] at w
      rw [show (1:Int)+1=2 by decide] at x
      have h := T.data.safe g (by omega)
      omega
    rfl
  · split
    · have last := T.data.last (by omega)
      rw [show r-(r-T.p)%2=r by omega] at last
      omega
    rfl

end Door

end Thin.Fold
