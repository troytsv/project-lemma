import LegalSuffix

namespace IntervalChomp.Periodic.Symbolic

inductive Bdd where
  | yes
  | no
  | test (index : Nat) (lo hi : Bdd)
  deriving DecidableEq

def Bdd.eval (assignment : Nat → Bool) : Bdd → Bool
  | .yes => true
  | .no => false
  | .test i lo hi => if assignment i then hi.eval assignment else lo.eval assignment

def Bdd.mk (i : Nat) (lo hi : Bdd) : Bdd :=
  if lo = hi then lo else .test i lo hi

theorem Bdd.eval_mk (i : Nat) (lo hi : Bdd) (assignment : Nat → Bool) :
    (Bdd.mk i lo hi).eval assignment = if assignment i then hi.eval assignment else lo.eval assignment := by
  unfold Bdd.mk
  split
  · subst hi
    simp
  · rfl

def Bdd.compl : Bdd → Bdd
  | .yes => .no
  | .no => .yes
  | .test i lo hi => .test i lo.compl hi.compl

theorem Bdd.eval_compl (a : Nat → Bool) (t : Bdd) :
    t.compl.eval a = !(t.eval a) := by
  induction t with
  | yes => rfl
  | no => rfl
  | test i lo hi hl hh => simp only [Bdd.compl,Bdd.eval,hl,hh]; split <;> rfl

def Bdd.remap (f : Nat → Bool ⊕ Nat) : Bdd → Bdd
  | .yes => .yes
  | .no => .no
  | .test i lo hi =>
      match f i with
      | .inl false => lo.remap f
      | .inl true => hi.remap f
      | .inr j => .mk j (lo.remap f) (hi.remap f)

theorem Bdd.eval_remap (a : Nat → Bool) (f : Nat → Bool ⊕ Nat) (t : Bdd) :
    (t.remap f).eval a = t.eval (fun i => (f i).elim id a) := by
  induction t with
  | yes => rfl
  | no => rfl
  | test i lo hi hl hh =>
    cases h : f i with
    | inl b => cases b <;> simp [Bdd.remap,Bdd.eval,h,hl,hh]
    | inr j => simp [Bdd.remap,Bdd.eval,h,hl,hh,Bdd.eval_mk]

def Bdd.meet : Nat → Bdd → Bdd → Option Bdd
  | 0, _, _ => none
  | _+1, .yes, t => some t
  | _+1, t, .yes => some t
  | _+1, .no, _ => some .no
  | _+1, _, .no => some .no
  | n+1, .test i l h, .test j L H =>
    if i < j then Bdd.mk i <$> (meet n l (.test j L H)) <*> (meet n h (.test j L H))
    else if j < i then Bdd.mk j <$> (meet n (.test i l h) L) <*> (meet n (.test i l h) H)
    else Bdd.mk i <$> (meet n l L) <*> (meet n h H)

private theorem Bdd.meet_spec (f : Nat) (l r : Bdd) (a : Nat → Bool) :
    (l.meet f r).map (Bdd.eval a) =
      (l.meet f r).map (fun _ => l.eval a && r.eval a) := by
  induction f generalizing l r with
  | zero => rfl
  | succ n ih =>
    cases l <;> cases r <;> simp [Bdd.meet,Bdd.eval]
    rename_i i ll lh j rl rh
    split
    · rename_i hij
      generalize hL : Bdd.meet n ll (.test j rl rh) = optL
      generalize hH : Bdd.meet n lh (.test j rl rh) = optH
      have el := ih ll (.test j rl rh)
      have eh := ih lh (.test j rl rh)
      rw [hL] at el
      rw [hH] at eh
      cases optL <;> cases optH <;> try rfl
      simp only [Option.map_some, Option.some.injEq] at el eh
      simp only [Functor.map, Seq.seq, Option.map_some, Option.bind_some, Option.some.injEq,
        Bdd.eval_mk,el,eh,Bdd.eval]
      cases a i <;> rfl
    · rename_i hij
      split
      · generalize hL : Bdd.meet n (.test i ll lh) rl = optL
        generalize hH : Bdd.meet n (.test i ll lh) rh = optH
        have el := ih (.test i ll lh) rl
        have eh := ih (.test i ll lh) rh
        rw [hL] at el
        rw [hH] at eh
        cases optL <;> cases optH <;> try rfl
        simp only [Option.map_some, Option.some.injEq] at el eh
        simp only [Functor.map, Seq.seq, Option.map_some, Option.bind_some, Option.some.injEq,
          Bdd.eval_mk,el,eh,Bdd.eval]
        cases a j <;> rfl
      · rename_i hji
        have eq : i=j := by omega
        subst j
        generalize hL : Bdd.meet n ll rl = optL
        generalize hH : Bdd.meet n lh rh = optH
        have el := ih ll rl
        have eh := ih lh rh
        rw [hL] at el
        rw [hH] at eh
        cases optL <;> cases optH <;> try rfl
        simp only [Option.map_some, Option.some.injEq] at el eh
        simp only [Functor.map, Seq.seq, Option.map_some, Option.bind_some, Option.some.injEq,
          Bdd.eval_mk,el,eh]
        cases a i <;> rfl

theorem Bdd.eval_meet {f : Nat} {l r t : Bdd} (h : l.meet f r = some t) (a : Nat → Bool) :
    t.eval a = (l.eval a && r.eval a) := by
  simpa only [h,Option.map_some,Option.some.injEq] using meet_spec f l r a

structure Action where
  legal : Bdd
  childLosing : Bdd
  remap : Nat → Bool ⊕ Nat

def winning (fuel : Nat) : List Action → Option Bdd
  | [] => some .no
  | action :: rest => do
    let w ← action.legal.meet fuel (action.childLosing.remap action.remap)
    let r ← winning fuel rest
    let n ← w.compl.meet fuel r.compl
    pure n.compl

theorem winning_spec {fuel : Nat} {actions : List Action} {w : Bdd}
    (ok : winning fuel actions = some w) (a : Nat → Bool) :
    w.eval a = actions.any (fun m => m.legal.eval a &&
      m.childLosing.eval (fun i => (m.remap i).elim id a)) := by
  induction actions generalizing w with
  | nil => simp [winning] at ok; subst w; rfl
  | cons m ms ih =>
    simp only [winning] at ok
    cases hb : m.legal.meet fuel (m.childLosing.remap m.remap) with
    | none => simp [hb] at ok
    | some b =>
      cases hr : winning fuel ms with
      | none => simp [hb,hr] at ok
      | some r =>
        cases hc : b.compl.meet fuel r.compl with
        | none => simp [hb,hr,hc] at ok
        | some c =>
          simp [hb,hr,hc] at ok
          subst w
          rw [Bdd.eval_compl,Bdd.eval_meet hc,Bdd.eval_compl,Bdd.eval_compl,ih hr,
            Bdd.eval_meet hb,Bdd.eval_remap]
          simp [Bool.not_and]

def losing (fuel : Nat) (domain : Bdd) (actions : List Action) : Option Bdd := do
  let w ← winning fuel actions
  domain.meet fuel w.compl

theorem losing_spec {fuel : Nat} {domain : Bdd} {actions : List Action} {l : Bdd}
    (ok : losing fuel domain actions = some l) (a : Nat → Bool) :
    l.eval a = (domain.eval a && !actions.any (fun m => m.legal.eval a &&
      m.childLosing.eval (fun i => (m.remap i).elim id a))) := by
  unfold losing at ok
  cases h : winning fuel actions with
  | none => simp [h] at ok
  | some w =>
    simp only [h] at ok
    rw [Bdd.eval_meet ok,Bdd.eval_compl,winning_spec h]

end IntervalChomp.Periodic.Symbolic

#print axioms IntervalChomp.Periodic.Symbolic.losing_spec
