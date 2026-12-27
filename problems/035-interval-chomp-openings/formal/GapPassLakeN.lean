import GapPassLakeCentral
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
open Current Current.Wide.Crest Current.Wide.Arch.CrestWord
namespace Bay
open Lake
variable {h : Nat} {f : Nat → Joint} {w z₀ : Tag}


def phase (h n:Nat) : List Context :=
  if h≤n then states .base else if n=4 then [.step 304] else [.boot 54,.step 243,.step 305]

def Nline (h j:Nat):Joint :=
  if h≤j then Lake.blank else if j=5 then Profile.first else if j=4 ∨ j=1 then behindH else solid

theorem linkN {c:Context} (l:8≤h) (e:h%2=0) (d:n%2=0) (b:6≤n) (v:c∈phase h n) :
    takeTwo (Nline h n) (Nline h (n-1)) c∈phase h (n-2):=by
  have all : ((phase h n).all fun c=>decide (takeTwo (Nline h n) (Nline h (n-1)) c∈phase h (n-2)))=true:=by
    unfold phase Nline
    by_cases g:h<n
    · rw [ite_eq_left (by omega:h≤n),ite_eq_left (by omega:h≤n),ite_eq_left (by omega:h≤n-1),
        ite_eq_left (by omega:h≤n-2)]
      decide +kernel
    by_cases w:h=n
    · subst n
      simp only [ite_eq_left (by omega:h≤h),ite_eq_right (by omega:¬h≤h-1),ite_eq_right (by omega:¬h≤h-2),
        ite_eq_right (by omega:h-1≠5),ite_eq_right (by omega:¬(h-1=4 ∨ h-1=1)),ite_eq_right (by omega:h-2≠4)]
      decide +kernel
    simp only [ite_eq_right (by omega:¬h≤n),ite_eq_right (by omega:¬h≤n-1),ite_eq_right (by omega:¬h≤n-2),
      ite_eq_right (by omega:n≠4),ite_eq_right (by omega:n≠5),ite_eq_right (by omega:¬(n=4 ∨ n=1)),
      ite_eq_right (by omega:¬(n-1=4 ∨ n-1=1))]
    by_cases t:n=6
    · subst n;decide +kernel
    rw [ite_eq_right (by omega:n-1≠5),ite_eq_right (by omega:n-2≠4)]
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all c v)

theorem driveN {c:Context} (l:8≤h) (e:h%2=0) (n:Nat)
    (line:∀ i,1≤i → i≤3+2*n+1 → f i=Nline h i)
    (d:c∈phase h (3+2*n+1)) (b:∀ t,c≠.start t):
    CrestRead.inside f Profile.right n (takeOne (f (3+2*n+1)) c)=1:=by
  induction n generalizing c with
  | zero =>
    change c∈phase h 4 at d
    rw [phase,ite_eq_right (by omega),ite_eq_left rfl,List.mem_singleton] at d
    subst c
    rw [CrestRead.inside,line _ (by omega) (by omega),line _ (by omega) (by omega),
      line _ (by omega) (by omega),line _ (by omega) (by omega)]
    simp only [Nline,show 3+2*0+1=4 by omega,ite_eq_right (by omega:¬h≤4),ite_eq_right (by omega:¬h≤3),
      ite_eq_right (by omega:¬h≤2),ite_eq_right (by omega:¬h≤1)]
    decide +kernel
  | succ n ih =>
    have y:=linkN l e (by omega) (by omega) d
    rw [show 3+2*(n+1)+1-2=3+2*n+1 by omega,show 3+2*(n+1)+1-1=3+2*(n+1) by omega,
      ←line _ (by omega) (by omega),←line _ (by omega) (by omega),Lake.next b] at y
    rw [CrestRead.inside]
    exact ih (fun i l u=>line i l (by omega)) y (by intro t z;cases z)

theorem bootN (l:8≤h) (e:h%2=0) (u:h≤3+2*n+3)
    (line:∀ i,1≤i → i≤3+2*n+3 → f i=Nline h i):
    CrestRead.inside f Profile.right n (header n f 7)=1:=by
  have d : Context.start 7∈phase h (3+2*n+3):=by rw [phase,ite_eq_left u];decide
  have y:=linkN l e (by omega) (by omega) d
  rw [show 3+2*n+3-2=3+2*n+1 by omega,show 3+2*n+3-1=3+2*n+2 by omega,
      ←line _ (by omega) (by omega),←line _ (by omega) (by omega)] at y
  exact driveN l e n (fun i l u=>line i l (by omega)) y (by intro t z;cases z)
#print axioms bootN
end Bay
end
end Screen.DuoPass.FifthHigh
