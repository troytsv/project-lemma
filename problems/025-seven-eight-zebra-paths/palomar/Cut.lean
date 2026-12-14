module

public import Std

@[expose] public section

namespace Strip
abbrev P := Nat × Nat
abbrev Edge := P × P
def fixed : List Edge := [((0,9),(2,12)), ((2,8),(5,10)), ((5,8),(3,11)), ((2,9),(5,11)), ((0,8),(2,11)), ((4,8),(1,10)), ((4,9),(1,11)), ((1,8),(4,10)), ((1,9),(4,11))]

def word (e : Edge) : List P :=
  if e = ((0,9),(2,12)) then [(2,12), (0,15), (2,18), (5,16), (3,19), (0,21)] else
  if e = ((2,8),(5,10)) then [(5,10), (3,13), (0,11), (2,14), (0,17), (2,20)] else
  if e = ((5,8),(3,11)) then [(3,11), (5,14), (2,16), (0,13), (2,10), (5,12), (3,15), (5,18), (3,21), (0,19), (3,17), (5,20)] else
  if e = ((2,9),(5,11)) then [(5,11), (3,14), (5,17), (3,20), (0,18), (2,15), (0,12), (3,10), (5,13), (3,16), (5,19), (2,21)] else
  if e = ((0,8),(2,11)) then [(2,11), (0,14), (2,17), (5,15), (3,12), (0,10), (2,13), (0,16), (2,19), (5,21), (3,18), (0,20)] else
  if e = ((4,8),(1,10)) then [(1,10), (4,12), (1,14), (4,16), (1,18), (4,20)] else
  if e = ((4,9),(1,11)) then [(1,11), (4,13), (1,15), (4,17), (1,19), (4,21)] else
  if e = ((1,8),(4,10)) then [(4,10), (1,12), (4,14), (1,16), (4,18), (1,20)] else
  if e = ((1,9),(4,11)) then [(4,11), (1,13), (4,15), (1,17), (4,19), (1,21)] else
  []

def embed (a : P) : P :=
  (a.1, if a.2 < 10 then a.2 else a.2 + 12)

def mark (a b : P) : List Edge :=
  if a.2 < 10 then (if b.2 < 10 then [] else [(a,b)])
  else (if b.2 < 10 then [(b,a)] else [])

def extra (a b : P) : List P :=
  if a.2 < 10 then (mark a b).flatMap word else ((mark a b).flatMap word).reverse

def step (a b : P) : Bool :=
  decide (((a.1+2=b.1 ∨ b.1+2=a.1) ∧ (a.2+3=b.2 ∨ b.2+3=a.2)) ∨
          ((a.1+3=b.1 ∨ b.1+3=a.1) ∧ (a.2+2=b.2 ∨ b.2+2=a.2)))

def legal (a : P) : List P → Bool
  | [] => true
  | b :: bs => step a b && legal b bs

def trace (a : P) : List P → List Edge
  | [] => []
  | b :: bs => mark a b ++ trace b bs

def grow (a : P) : List P → List P
  | [] => []
  | b :: bs => extra a b ++ embed b :: grow b bs

def seam (a b : P) : Prop :=
  legal (embed a) (extra a b ++ [embed b]) = true ∧
  trace (embed a) (extra a b ++ [embed b]) = mark a b

instance (a b : P) : Decidable (seam a b) := by unfold seam; infer_instance

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

theorem seams : ∀ e ∈ fixed, seam e.1 e.2 ∧ seam e.2 e.1 := by decide +kernel

def strip := fixed.flatMap word
theorem tiles : strip.Nodup ∧ strip.length = 72 ∧
    ∀ x ∈ strip, x.1 < 6 ∧ 10 ≤ x.2 ∧ x.2 < 22 := by decide +kernel

theorem splice (a b : P) (s : step a b = true) (h : ∀ e ∈ mark a b, e ∈ fixed) :
    seam a b := by
  by_cases u : a.2 < 10 <;> by_cases v : b.2 < 10
  · simp [seam,extra,mark,embed,trace,legal,u,v]
    exact s
  · exact (seams (a,b) (h _ (by simp [mark,u,v]))).1
  · exact (seams (b,a) (h _ (by simp [mark,u,v]))).2
  · have ua : ¬ a.2 + 12 < 10 := by omega
    have vb : ¬ b.2 + 12 < 10 := by omega
    simp [seam,extra,mark,embed,trace,legal,u,v,step,ua,vb]
    simp [step] at s
    omega

theorem glue (a b : P) (w xs : List P) (hw : legal a (w ++ [b]) = true)
    (hx : legal b xs = true) :
    legal a (w ++ b :: xs) = true ∧ trace a (w ++ b :: xs) =
      trace a (w ++ [b]) ++ trace b xs := by
  induction w generalizing a with
  | nil => simp [legal,trace,hx] at hw ⊢; exact hw
  | cons c w ih =>
    simp only [List.cons_append,legal,Bool.and_eq_true] at hw
    obtain ⟨i,j⟩ := ih c hw.2
    simp [trace,legal,hw.1,i,j]

theorem grow_ok (a : P) (xs : List P) (h : legal a xs = true)
    (d : ∀ e ∈ trace a xs, e ∈ fixed) :
    legal (embed a) (grow a xs) = true ∧
    trace (embed a) (grow a xs) = trace a xs ∧
    (grow a xs).Perm (xs.map embed ++ (trace a xs).flatMap word) := by
  induction xs generalizing a with
  | nil => simp [grow,trace,legal]
  | cons b xs ih =>
    simp only [legal,Bool.and_eq_true] at h
    simp only [trace,List.mem_append] at d
    obtain ⟨s,t⟩ := splice a b h.1 (fun e he => d e (.inl he))
    obtain ⟨u,v,w⟩ := ih b h.2 (fun e he => d e (.inr he))
    obtain ⟨i,j⟩ := glue (embed a) (embed b) (extra a b) (grow b xs) s u
    refine ⟨i,?_,?_⟩
    · rw [grow,j,t,v,trace]
    · have k : (extra a b).Perm ((mark a b).flatMap word) := by
        unfold extra
        split
        · exact List.Perm.refl _
        · exact List.reverse_perm _
      rw [grow,trace,List.flatMap_append,List.map_cons,List.cons_append]
      exact (k.append (w.cons (embed b))).trans
        (List.perm_middle.trans ((List.perm_append_comm_assoc _ _ _).cons _))

end Strip
