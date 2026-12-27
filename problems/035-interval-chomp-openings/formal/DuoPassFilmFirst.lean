import DuoPassFilmCorner
import CrestPassFilmEdge
import DuoPassNestHome
import GapPassFilm
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle


theorem edges (s:Bounds a c k m) : EdgeLaw a c k m := by
  intro t P h x _ d
  rcases d with ⟨l,u⟩|rfl
  · exact h.edgeLeft s x l u
  exact h.corner s (h.cutDesk s)

theorem forward (s:Bounds a c k m) (d:HighLaw a c k m)
    (i j : Nat) (v : Screen.slot m i) (il : 4≤i) (jl : 6*a+i-m≤j) (ju : j<6*a-1) :
    Loss a c off (board a c i (j+1-5*a) 0 i (atPt j) nil) :=
  first s (fun {_} {_} {_}=>gap s) (edges s) d (Nest.homes s) i j v il jl ju
#print axioms edges
#print axioms forward
end
end Screen.DuoPass.Film
