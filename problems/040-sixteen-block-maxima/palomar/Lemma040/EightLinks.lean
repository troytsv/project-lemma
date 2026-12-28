module

public import Lemma040.EightBase

@[expose] public section

/-! Local inclusion, obligations and transport hints. Adapted from Cov.Rename,
Cov.Plane.marks and Cov.Pack.link. A valid predecessor need only be contained. -/
namespace Eight
open Column
set_option autoImplicit false

def low (w : Nat) := w &&& 65535

def phases (s : Pos) (x p : Nat) (t : Pos) : Bool :=
  if s.tag = 9 then
    if x = 0 then !(t.tag == 9) && (t.tag % 10 == s.paid.length)
    else (t.tag == 9) && (Cov.Rename.slot p 0 == 0)
  else !(t.tag == 9) && (t.tag % 10 == s.tag % 10)

def fitsTarget (s : Pos) (x p : Nat) (t : Pos) : Bool :=
  let images := (x :: s.paid).map (Cov.Rename.image p)
  (Cov.Rename.image p (2^16 - 1) == 2^16 - 1) &&
  t.paid.all images.contains &&
  phases s x p t &&
  (allLow t.paid || (decide (5 ≤ count x) && (lows t.paid == lows s.paid)))

theorem fits_target {s t : Pos} {x p : Nat} (ok : fitsTarget s x p t = true) :
    Target s x p t := by
  simp only [fitsTarget, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨h,inc⟩,ph⟩,lt⟩ := ok
  refine ⟨h,inc,?_,fun ne => lt.resolve_left ne⟩
  unfold phases at ph
  split at ph
  · rename_i hs
    rw [ite_eq_left hs]
    split at ph
    · rename_i hx
      rw [ite_eq_left hx]
      simpa using ph
    · rename_i hx
      rw [ite_eq_right hx]
      simpa using ph
  · rename_i hs
    rw [ite_eq_right hs]
    simpa using ph

def link (s : Pos) (B : List Pos) (w : Nat) : Bool :=
  match B[w >>> 80]? with
  | some t => fitsTarget s (low w) (w >>> 16) t
  | none => false

theorem link_hit {s : Pos} {B : List Pos} {w : Nat} (ok : link s B w = true) :
    ∃ t ∈ B, Target s (low w) (w >>> 16) t := by
  unfold link at ok
  split at ok
  next t h => exact ⟨t,List.mem_of_getElem? h,fits_target ok⟩
  next => contradiction

def linkMarks : List Nat → Nat
  | [] => 0
  | w :: W => (1 <<< index (low w)) ||| linkMarks W

theorem covered {W : List Nat} {x : Nat} (h : (linkMarks W).testBit (index x) = true) :
    ∃ w ∈ W, low w = x := by
  induction W with
  | nil => simp [linkMarks] at h
  | cons w W ih =>
    rw [linkMarks,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    rcases h with h|h
    · exact ⟨w,List.mem_cons_self,by unfold index at h; omega⟩
    · obtain ⟨a,ha,eq⟩ := ih h
      exact ⟨a,List.mem_cons_of_mem w ha,eq⟩

def fills (s : Pos) (B : List Pos) (links : List Nat) (obligations : Nat) :=
  ((obligations &&& linkMarks links) == obligations) && links.all (link s B)

theorem fills_hit {s : Pos} {B : List Pos} {W : List Nat} {ob x : Nat}
    (ok : fills s B W ob = true) (h : ob.testBit (index x) = true) :
    ∃ t ∈ B, ∃ p, Target s x p t := by
  obtain ⟨he,hg⟩ := Bool.and_eq_true_iff.mp ok
  have eq := congrArg (fun a : Nat => a.testBit (index x)) (eq_of_beq he)
  change (ob &&& linkMarks W).testBit (index x) = ob.testBit (index x) at eq
  rw [Nat.testBit_and,h] at eq
  obtain ⟨w,hw,rfl⟩ := covered (by simpa using eq : (linkMarks W).testBit (index x) = true)
  obtain ⟨t,ht,go⟩ := link_hit (List.all_eq_true.mp hg w hw)
  exact ⟨t,ht,_,go⟩

end Eight
