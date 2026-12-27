import Bottleneck

namespace Fixed
open JournalSix Interval

/- In row t+1, w = t*k. On the two sides of the opening,
   a pair starts at even and odd offsets respectively. -/
def openCell (a k i w u : Nat) : Prop :=
  u<a ∧ u≤w+k ∧ (u<i ∨ i+w<u) ∧ i+w<u+a+k

def next (i u : Nat) := if (u<i ∧ u%2=0) ∨ (i≤u ∧ u%2=1) then u+1 else u-1
def buddy (a i x : Nat) := x/a*a+next i (x%a)

variable {a c k x h i j t s u v w n : Nat}

theorem mates (ik : i≤k) (ka : k<a) (oa : a%2=1) (ek : k%2=0) (ei : i%2=0)
    (ew : w%2=0) (e : openCell a k i w u) :
    openCell a k i w (next i u) ∧ next i (next i u)=u ∧
    (next i u=u+1 ∨ u=next i u+1) := by
  unfold openCell at *
  unfold next
  split <;> split <;> omega

theorem aligned (oa : a%2=1) (ek : k%2=0) (ei : i%2=0)
    (ew : w%2=0) (en : n%2=0) (nk : k≤n)
    (e : openCell a k i w u) (b : openCell a k i (w+n) v)
    (hit : (u≤v ∧ v≤u+n) ∨ v+a+k≤u+n) :
    ((u≤next i v ∧ next i v≤u+n) ∨ next i v+a+k≤u+n) ∨
    ((next i u≤next i v ∧ next i v≤next i u+n) ∨ next i v+a+k≤next i u+n) := by
  unfold openCell at *
  unfold next
  split <;> split <;> omega

theorem modrow (b : u<a) : (t*a+u)/a=t ∧ (t*a+u)%a=u := by
  have gt : a>0 := by omega
  rw [Nat.mul_comm t, Nat.mul_add_div gt,Nat.div_eq_of_lt b,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt b]
  simp

theorem atRow (a i t u : Nat) (v : u<a) :
    buddy a i (t*a+u)=t*a+next i u := by
  unfold buddy
  rw [(modrow (t:=t) v).1,(modrow (t:=t) v).2]

theorem cell (lt : c<a) (b : i<a) (d : u<a) :
    left a c (a+i) ((1+t)*a+u) ↔ openCell a (a-c) i (t*(a-c)) u := by
  change ((0<(1+t)*a+u ∧ S a c ((1+t)*a+u)) ∧ ¬Hit a c (a+i) ((1+t)*a+u)) ↔ _
  have g := band (h:=1) (s:=t) lt b d
  rw [Nat.one_mul] at g
  rw [rank lt d,g,Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.one_mul]
  unfold openCell
  omega

theorem express (lt : c<a) (b : i<a) (e : left a c (a+i) x) :
    ∃ t u, x=(1+t)*a+u ∧ openCell a (a-c) i (t*(a-c)) u := by
  obtain ⟨n,u,h,rfl⟩ := divrow (a:=a) (by omega) x
  cases n with
  | zero =>
    have g := small e.1.2
    have f := e.1.1
    rw [Nat.zero_mul] at g f
    omega
  | succ t =>
    rw [show t+1=1+t by omega] at e ⊢
    exact ⟨t,u,rfl,(cell lt b h).mp e⟩

end Fixed
