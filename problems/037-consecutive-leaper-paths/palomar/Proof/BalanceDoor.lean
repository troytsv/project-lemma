module

public import Proof.Door

@[expose] public section

namespace Thin.Fold.Door
variable {r : Int} (T : Door r)

theorem outside (i : Int) (h : i<0 ∨ r≤i) :
    T.next i=0 ∧ T.bar i=0 ∧ T.bend i=0 := by
  unfold bar next bend bit
  refine ⟨?_,?_,?_⟩ <;> split <;> omega

theorem beforeLast {i : Int} (h : i=r-1) (d : i%2=T.p) : T.c (i+1)=T.v := by
  have := T.tall
  have := T.tick r (by omega) (by omega)
  have := T.stop
  have := T.data.value r (by omega) (by omega)
  have := T.bits r
  rw [show i+1=r by omega]
  omega

theorem front {i : Int} (l : 0≤i) (h : i≤r) (d : i%2=T.p) :
    T.bar i+T.main i+T.bend (i-1) =
      if i=0 then 1+T.u else if i=r then T.v else 1 := by
  have a := T.tall
  have := T.data.value i l h
  have := T.bits i
  have := T.tick i l h
  have m := T.quota l h
  by_cases z : i=0
  · subst i
    have p : T.p=0 := by omega
    have := T.outside (0-1) (by omega)
    have := T.data.top
    have := T.data.top'
    have := T.start
    have := T.data.first
    have y : T.u=1 → T.e 0=1 := fun t => p ▸ T.data.clear t
    rw [p] at this
    rw [ite_eq_left rfl]
    unfold back next bit at m
    unfold bar bit
    split at m <;> split at m <;> split <;> omega
  rw [ite_eq_right z]
  by_cases b : i=r
  · subst i
    rw [ite_eq_left rfl]
    have := T.noTurn
    have := T.outside r (by omega)
    have := T.data.bot
    have := T.data.bot'
    have := T.stop
    have := T.data.tame
    have last := T.data.last
    rw [show r-(r-T.p)%2=r by omega] at last
    unfold back bit at m
    split at m <;> omega
  rw [ite_eq_right b]
  have e : i=r-1 → T.c (i+1)=T.v := fun j => T.beforeLast j d
  have z' : i=r-1 → T.v=1 → 1≤T.e i := by
    intro _ h'
    have j := T.data.last h'
    rwa [show r-(r-T.p)%2=i by omega] at j
  unfold back next bit at m
  unfold bar bend bit
  rw [show i-1+1=i by omega]
  split at m <;> split at m <;> split <;> split <;> omega

theorem rear {i : Int} (l : 0≤i) (h : i≤r) (d : i%2≠T.p) :
    T.bar (i-1)+T.next (i-1) =
      if i=0 then 0 else if i=r then 1+T.v else 1-T.c i := by
  have := T.tall
  have := T.data.low
  have := T.data.high
  by_cases z : i=0
  · have := T.outside (i-1) (by omega)
    rw [ite_eq_left z];omega
  rw [ite_eq_right z]
  have dp : (i-1)%2=T.p := by omega
  have tick := T.tick (i-1) (by omega) (by omega)
  rw [show i-1+1=i by omega] at tick
  have := T.bits (i-1)
  have := T.data.value (i-1) (by omega) (by omega)
  have last : i=r → T.c i=T.v := by
    intro g
    have e := T.beforeLast (i:=i-1) (by omega) dp
    rwa [show i-1+1=i by omega] at e
  have end' : i=r → T.v=1 → 1≤T.e (i-1) := by
    intro j e
    have u := T.data.last e
    rwa [show r-(r-T.p)%2=i-1 by omega] at u
  unfold bar next bit
  split <;> split <;> split <;> omega

theorem spend_off {i : Int} (l : 0≤i) (h : i≤r) (d : i%2≠T.p) :
    T.main i=0 ∧ T.bend (i-1)=0 ∧ T.back (i+1)+T.bend i=(if i=r then 0 else T.c i) ∧
    T.bar i=(if i=r then 0 else 1) := by
  have := T.limits i
  have := T.amount i
  have := T.quota l h
  have := T.data.low
  have := T.data.high
  have no := (T.data.value i l h).2.2 d
  have := T.tick i l h
  have := T.bits i
  refine ⟨by omega,?_,?_,?_⟩
  · unfold bend bit;rw [show i-1+1=i by omega];split <;> omega
  · by_cases t : i=r
    · subst i
      have := T.outside r (by omega)
      unfold back bit;rw [ite_eq_left (show r=r from rfl)]
      split <;> omega
    have := T.data.value (i+1) (by omega) (by omega)
    unfold back bend bit; rw [ite_eq_right t]
    split <;> split <;> omega
  unfold bar bit; split <;> split <;> omega

theorem degree (i : Int) (l : 0≤i) (h : i≤r) :
    T.bar (i-1) + T.bar i + T.spend i +
      (if i=0 then 1-T.u else 0) + (if i=r then 1-T.v else 0) = 2 := by
  have := T.tall
  unfold spend
  by_cases d : i%2=T.p
  · have := T.front l h d
    have b : T.bar (i-1)=if i=0 then 0 else 1 := by
      unfold bar bit;split <;> split <;> omega
    have n : T.next (i-1)=0 := by
      have := T.limits (i-1)
      by_cases t : T.next (i-1)=1
      · have := T.next_ok t;omega
      omega
    have w : T.back (i+1)=0 := by
      have := T.limits (i+1)
      by_cases t : T.back (i+1)=1
      · have := T.back_ok t;omega
      omega
    have g : T.bend i=0 := by unfold bend bit;split <;> omega
    by_cases e : i=0
    · simp only [ite_eq_left e,ite_eq_right (show i≠r by omega)] at *;omega
    by_cases w : i=r
    · simp only [ite_eq_left w,ite_eq_right e] at *;omega
    simp only [ite_eq_right e,ite_eq_right w] at *;omega
  have := T.rear l h d
  have := T.spend_off l h d
  have orig : i=0 → T.c i=T.u := by rintro rfl; exact T.start
  by_cases e : i=0
  · simp only [ite_eq_left e,ite_eq_right (show i≠r by omega)] at *;omega
  by_cases w : i=r
  · simp only [ite_eq_left w,ite_eq_right e] at *;omega
  simp only [ite_eq_right e,ite_eq_right w] at *;omega

end Thin.Fold.Door
