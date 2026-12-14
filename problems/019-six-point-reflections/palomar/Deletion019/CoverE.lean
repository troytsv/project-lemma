module

public import Deletion019.Worst133

@[expose] public section

namespace Score27Pilot.E
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev W := ℤ × ℤ × ℤ

def pts : List W := [(0,0,0),(0,0,1),(0,0,-4),(1,0,0),(1,0,2),(0,1,0)]

def reflect (i : ℕ) : W :=
  let a := pts[i/6]?.getD (0,0,0)
  let b := pts[i%6]?.getD (0,0,0)
  (2*a.1-b.1,2*a.2.1-b.2.1,2*a.2.2-b.2.2)

def row (i j : ℕ) : W :=
  let a := reflect i
  let b := reflect j
  (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)

def disjoint (i j : ℕ) : Bool :=
  let a := i/6
  let b := i%6
  let c := j/6
  let d := j%6
  a != b && a != c && a != d && b != c && b != d && c != d

def omits (v i j : ℕ) : Bool :=
  v != i/6 && v != i%6 && v != j/6 && v != j%6

def first : List W := [(2, 0, -5), (1, 0, -7), (1, 0, -10), (2, 0, 11), (1, 0, 13), (3, 0, 11)]
def second : List W := [(2, -1, -4), (1, -2, 4), (1, -2, 6), (1, -1, -6), (3, -1, 2), (1, 2, 6), (1, -1, 8), (1, -1, 10), (2, 1, 8), (1, 1, 4), (2, -1, 12), (1, -2, -8), (1, -2, -6), (3, -1, 12), (1, 2, 8), (0, 1, 3), (3, -1, 10), (1, 2, 10), (0, 1, 5), (1, 1, 6), (1, 1, 12), (3, -2, 2), (3, -2, 8)]
def invalid : List (ℕ × ℕ) := [(0, 1), (0, 3), (0, 4), (0, 5), (0, 9), (0, 15), (0, 16), (0, 17), (0, 19), (0, 23), (0, 26), (0, 33), (1, 3), (1, 4), (1, 5), (1, 9), (16, 27), (7, 15), (1, 24), (15, 28), (1, 28), (1, 35), (2, 4), (2, 5), (2, 15), (2, 21), (4, 12), (2, 35), (3, 5), (4, 5), (3, 12), (10, 13), (3, 20), (10, 26), (10, 29), (21, 29), (4, 18), (9, 25), (4, 26), (22, 35), (5, 24), (9, 35), (7, 26), (14, 29), (13, 20), (14, 34), (17, 20), (20, 33), (24, 34)]
def keys : List (List ℕ) := [[7, 47, 49, 5, 8, 32, 9, 10, 1, 3, 11, 35, 39, 13, 31, 6, 12, 29, 4, 2, 0, 52, 54], [21, 102, 103, 20, 24, 99, 22, 23, 14, 17, 25, 100, 101, 27, 98, 19, 26, 97, 18, 16, 15, 104, 105], [48, 45, 46, 44, 55, 38, 50, 53, 28, 34, 55, 42, 43, 57, 37, 41, 56, 36, 40, 33, 30, 48, 51], [83, 110, 108, 78, 82, 109, 63, 61, 62, 65, 66, 120, 118, 74, 111, 71, 76, 114, 75, 68, 76, 122, 116], [95, 128, 127, 92, 96, 124, 90, 89, 85, 86, 91, 130, 129, 93, 125, 89, 94, 126, 90, 87, 88, 132, 131], [84, 107, 106, 81, 80, 112, 60, 58, 69, 67, 59, 123, 121, 64, 115, 73, 70, 117, 77, 72, 79, 119, 113]]

def det (r s : W) := r.1*s.2.1 - s.1*r.2.1

/-- If the first row vanishes then so does the second, in characteristic zero or at least 29. -/
def same (r s : W) : Bool :=
  ((r.1 != 0 && r.1.natAbs ≤ 18) || (r.2.1 != 0 && r.2.1.natAbs ≤ 18)) &&
    det r s == 0 && r.1*s.2.2 == s.1*r.2.2 && r.2.1*s.2.2 == s.2.1*r.2.2

def bad (r : W) : Bool :=
  (r.1 == 0 && r.2.1 == 0 && r.2.2 != 0 && r.2.2.natAbs ≤ 18) ||
  invalid.any (fun t => same r (row t.1 t.2)) ||
  same r (row 3 17) || same r (row 3 32) ||
  (same r (row 1 26) && same r (row 13 18))

def covered (v : ℕ) (allowed : List W) (i j : ℕ) : Bool :=
  !(i < j && disjoint i j && omits v i j) ||
  (i == 3 && j == 10) || (i == 20 && j == 24) ||
  allowed.any (same (row i j)) || bad (row i j)

def allRows (v : ℕ) (allowed : List W) : Bool :=
  (List.range 36).all fun i => (List.range 36).all (covered v allowed i)

def ev (r : W) (x y d : ℤ) := r.1*x + r.2.1*y + r.2.2*d

def fits (r s : W) (xs : List ℕ) : Bool :=
  match xs with
  | [a,b,c,e,f,g] =>
    let d := (b:ℤ)-a
    let x := (e:ℤ)-a
    let y := (g:ℤ)-a
    d != 0 && d.natAbs ≤ 18 && det r s != 0 && (det r s).natAbs ≤ 18 &&
      (c:ℤ) == (a:ℤ)-4*d && (f:ℤ) == (e:ℤ)+2*d &&
      ev r x y d == 0 && ev s x y d == 0
  | _ => false

def tableFits : Bool :=
  keys.length == first.length && (first.zip keys).all fun pair =>
    pair.2.length == second.length && (second.zip pair.2).all fun other =>
      fits pair.1 other.1 (candidates[other.2]?.getD [])

theorem covers :
    (invalid.all (fun t => t.1 < t.2 && t.2 < 36 && !(disjoint t.1 t.2))) = true ∧
    row 3 10 = (0,0,0) ∧ row 20 24 = (0,0,0) ∧
    allRows 5 first = true ∧ allRows 1 second = true ∧ tableFits = true := by
  decide +kernel

#print axioms covers
end Score27Pilot.E
