module

public import Deletion019.CutSound

@[expose] public section

namespace SharedD
open Finset Modular019 Score27Path Score27Pilot
open Score27Pilot.E (W evalK)

abbrev Entry := ℕ × ℤ × ℤ × ℤ × ℤ
abbrev Branch := ℕ × List Entry

def hit (T : List W) (rows : List (List ℕ)) (r s : W) (e : Entry) : Bool :=
  let (i,a,d,u,v) := e
  match rows[i]? with
  | some xs => fitsRow T r s a d u v xs
  | none => false

def branch (T : List W) (rows : List (List ℕ)) (cuts : List Cut) (r : W) (b : Branch) : Bool :=
  match cuts[b.1]? with
  | none => false
  | some c => b.2.length == c.lines.length &&
      (c.lines.zip b.2).all (fun (s,e) => hit T rows r s e)

def complete (T : List W) (rows : List (List ℕ)) (first : Cut)
    (cuts : List Cut) (branches : List Branch) : Bool :=
  branches.length == first.lines.length &&
    (first.lines.zip branches).all (fun (r,b) => branch T rows cuts r b)

private theorem zip_pair {α β : Type} {xs : List α} {ys : List β} {x : α}
    (hlen : ys.length = xs.length) (hx : x ∈ xs) :
    ∃ y, (x,y) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      simp only [List.length_cons,Nat.succ.injEq] at hlen
      rcases List.mem_cons.mp hx with rfl|h
      · exact ⟨b,by simp⟩
      · obtain ⟨y,hy⟩ := ih hlen h
        exact ⟨y,by simp [hy]⟩


theorem crossing {K : Type} [Field K] [DecidableEq K] (p : ℕ) [CharP K p]
    (hp : p=0 ∨ 29 ≤ p) {T : List W} {x y : K} {C : Rejects} {rows : List (List ℕ)}
    {first : Cut} {cuts : List Cut} {branches : List Branch}
    (ha : accepts T C first = true) (hb : cuts.all (accepts T C) = true)
    (hc : complete T rows first cuts branches = true) (H : Sat T x y) :
    ∃ xs ∈ rows, ∃ t k : K, k ≠ 0 ∧
      points K xs = (chart K T x y).image (fun z => t+k*z) := by
  obtain ⟨r,hr,er⟩ := H.line p hp ha
  simp only [complete,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hc
  obtain ⟨b,hb'⟩ := zip_pair hc.1 hr
  have h : branch T rows cuts r b = true := hc.2 (r,b) hb'
  unfold branch at h
  cases hcut : cuts[b.1]? with
  | none => simp [hcut] at h
  | some c =>
    have hey : accepts T C c = true := List.all_eq_true.mp hb c (List.mem_of_getElem? hcut)
    obtain ⟨s,hs,es⟩ := H.line p hp hey
    simp only [hcut,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
    obtain ⟨e,he⟩ := zip_pair h.1 hs
    have he' : hit T rows r s e = true := h.2 (s,e) he
    obtain ⟨i,a,d,u,v⟩ := e
    cases hrow : rows[i]? with
    | none => simp [hit,hrow] at he'
    | some xs =>
      simp only [hit,hrow] at he'
      exact ⟨xs,List.mem_of_getElem? hrow,fit_image p hp he' er es⟩

theorem exclude_chart {K : Type} [Field K] [DecidableEq K] (p : ℕ) [CharP K p]
    (hp : p=0 ∨ p.Prime ∧ 29 ≤ p) {T : List W} {C : Rejects} {rows : List (List ℕ)}
    {first : Cut} {cuts : List Cut} {branches : List Branch}
    (valid : rows.all checked = true) (ha : accepts T C first = true)
    (hb : cuts.all (accepts T C) = true) (hc : complete T rows first cuts branches = true)
    (x y : K) : ¬ ExactScores (chart K T x y) := by
  intro h
  have H : Sat T x y := ⟨h.card,h.free,h.score.le,fun z hz => (h.erased z hz).ge⟩
  obtain ⟨xs,hxs,_,_,hd,he⟩ := crossing p (hp.imp_right And.right) ha hb hc H
  exact no_image p hp (List.all_eq_true.mp valid _ hxs) h hd he

#print axioms crossing
#print axioms exclude_chart
end SharedD
