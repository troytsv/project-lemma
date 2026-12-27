import Curtain
namespace EvenCut
open Interval JournalSix
noncomputable section

structure Size (a c : Nat) : Prop where
  offset : 8≤c
  wide : 4*c≤a+2
  aEven : a%2=0
  cEven : c%2=0

def cutN (a c : Nat) := 12*a-3*c-1
def island (a c : Nat) := hole (a+6-2*c) (a-1)
def window (a c l u : Nat) :=
  ∃ j, j%2=1 ∧ j+5≤c ∧ l+c=a+1-j ∧ u+j=a

def offset (a c : Nat) := 3*a+4-2*c
def freeGame (a c : Nat) := hole (a+4-2*c) (a-3)

/-- A winning exit below X_0. The second pair of equal parities counts
    X and W respectively, starting at the first ordinary column. -/
def earlier (a c : Nat) (P : Board) :=
  ∃ t, 1≤t ∧ t+4≤c ∧
    (t+pop P (a-3) (a-1))%2=1 ∧
    pop P a (a+t)%2=0 ∧ pop P 0 t%2=bit P (a-1)

variable {a c x : Nat}

theorem Size.region (s : Size a c) : Region a c := by
  have := s.wide; have := s.offset; unfold Region; omega

theorem first (s : Size a c)
    (w : Windows a c (Physical.Board a c) (cutN a c) (window a c)) :
    Local a c off (Physical.Board a c) (cutN a c) (island a c) off := by
  have := s.wide; have := s.offset; have := s.cEven
  refine curtain (fullAfter s.region (by unfold cutN; omega)) (by omega) w ?_ ?_
  · rintro l u ⟨j,h1,h2,h3,h4⟩
    omega
  intro i h k
  by_cases far : a-c≤i
  · exact ⟨a-c,a-1,⟨1,by omega,by omega,by omega,by omega⟩,far,k⟩
  exact ⟨a+6-2*c,a+5-c,⟨c-5,by omega,by omega,by omega,by omega⟩,h,by omega⟩

theorem unmarked (s : Size a c) : ¬earlier a c (freeGame a c) := by
  have := s.wide; have := s.offset
  rintro ⟨t,p,q,h,j,_⟩
  rw [popfull (by intro z u v; unfold freeGame hole; omega)] at h j
  omega

structure Guards (a c : Nat) : Prop where
  low : Windows a c (Physical.Board a c) (cutN a c) (window a c)
  high : Local a c off (island a c) (offset a c) (freeGame a c) (earlier a c)

theorem transfer (s : Size a c) (w : Guards a c) :
    opening a c x ↔ ∃ t, x+5*c=15*a+3+t ∧
      goodAt a c (earlier a c) (freeGame a c) t := by
  have := s.wide; have := s.offset
  have low := (first s w.low).hole (by omega)
    (fullAfter s.region (by unfold cutN; omega)) (fun t => t) x
  have high := w.high.hole (by omega)
    (by intro i; unfold island hole offset; omega) (unmarked s)
  rw [physicalOpen s.region,low]
  unfold cutN at *
  unfold offset at high
  constructor
  · rintro ⟨j,h,g⟩
    obtain ⟨t,e,u⟩ := (high j).mp g
    exact ⟨t,by omega,u⟩
  · rintro ⟨t,h,g⟩
    exact ⟨3*a+4-2*c+t,by omega,(high _).mpr ⟨t,rfl,g⟩⟩

#print axioms first
#print axioms unmarked
#print axioms transfer
end
end EvenCut
