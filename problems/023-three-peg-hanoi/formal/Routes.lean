import Sample
namespace EC5.Sample
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

def routev3 : List (Move 5) := [(0,2), (1,1), (0,1), (2,2), (0,0), (1,2), (0,2), (3,1), (0,1), (1,0), (0,0), (2,1), (0,2), (1,1), (0,1), (4,2), (0,2), (1,0), (0,0), (2,2), (0,1), (1,2), (0,2), (3,0), (0,0), (1,1), (0,1), (2,0), (0,2), (1,0), (0,0), (4,1)]
def routev6 : List (Move 5) := [(0,1), (1,2), (0,2), (2,1), (0,0), (1,1), (0,1), (3,2), (0,2), (1,0), (0,0), (2,2), (0,1), (1,2), (0,2), (4,1), (0,1), (1,0), (0,0), (2,1), (0,2), (1,1), (0,1), (3,0), (0,0), (1,2), (0,2), (2,0), (0,1), (1,0), (0,0), (4,2)]
def routev22 : List (Move 5) := [(0,2), (1,1), (0,1), (2,2), (0,0), (1,2), (0,2), (3,1), (0,1), (1,0), (0,0), (2,1), (0,2), (1,1), (0,1), (4,2), (0,0), (1,2), (0,2), (0,1), (1,0), (0,0), (0,2), (1,1), (0,1), (4,0)]
def routev25 : List (Move 5) := [(0,2), (1,1), (0,1), (2,2), (0,0), (1,2), (0,2), (3,1), (0,1), (1,0), (0,0), (2,1), (0,2), (1,1), (0,1), (4,2)]
def routev41 : List (Move 5) := [(0,1), (1,2), (0,2), (2,1), (0,0), (1,1), (0,1), (3,2), (0,2), (1,0), (0,0), (2,2), (0,1), (1,2), (0,2), (4,1), (0,0), (1,1), (0,1), (0,2), (1,0), (0,0), (0,1), (1,2), (0,2), (4,0)]
def routev44 : List (Move 5) := [(0,1), (1,2), (0,2), (2,1), (0,0), (1,1), (0,1), (3,2), (0,2), (1,0), (0,0), (2,2), (0,1), (1,2), (0,2), (4,1)]

def routes : List (View 5 × List (Move 5)) := [
  (v3, routev3),
  (v6, routev6),
  (v22, routev22),
  (v25, routev25),
  (v41, routev41),
  (v44, routev44)]

theorem paths : routes.all (fun t => walk t.1 (view (opening 5)) t.2) = true := by
  decide +kernel

theorem covers_routes : ∀ x y z : Peg, x ≠ y → x ≠ z → y ≠ z →
    routes.any (fun t => same t.1 (arrival x y z)) = true := by decide +kernel

theorem reachable (x y z : Peg) (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) :
    Arrived (arrival x y z) := by
  obtain ⟨⟨v,ms⟩,mem,eq⟩ := List.any_eq_true.mp (covers_routes x y z a b c)
  change same v (arrival x y z) = true at eq
  rw [← (same_iff _ _).mp eq]
  exact walk_sound (moves:=ms) .initial (List.all_eq_true.mp paths _ mem)

theorem reentry_reachable {n : Nat} (hn : 5 < n) {s : State n} {a : Move n}
    (r : Reach true s) (sep : ¬aligned s.pos) (l : legal true s a)
    (ret : aligned (step s a).pos) :
    Arrived (project hn (view (step s a))) := by
  obtain ⟨x,y,z,i,j,k,eq⟩ := return_key hn r sep l ret
  rw [eq]
  exact reachable x y z i j k

end EC5.Sample
