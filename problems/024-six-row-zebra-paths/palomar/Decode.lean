module

public import Weave

@[expose] public section

namespace Weave
open Strip

def fresh (x : P) := 10 ≤ x.2 ∧ x.2 < 22

theorem outside (x : P) : ¬ fresh (embed x) := by
  unfold fresh embed
  split <;> simp <;> omega

theorem embed_eq {x y : P} (h : embed x = embed y) : x = y := by
  simp only [embed,Prod.mk.injEq] at h
  apply Prod.ext h.1
  by_cases u : x.2 < 10 <;> by_cases v : y.2 < 10 <;> simp [u,v] at h <;> omega

theorem inside {d : Plan} (hd : Valid d) {a b : P} (hs : ∀ e ∈ mark a b, e ∈ fixed) :
    ∀ x ∈ links d a b, fresh x := by
  intro x hx
  have hm : x ∈ (mark a b).flatMap (route d) := by
    unfold links at hx
    split at hx
    · exact hx
    · exact List.mem_reverse.mp hx
  obtain ⟨e,i,j⟩ := List.mem_flatMap.mp hm
  have hs' := hd.2.1.mem_iff.mp (List.mem_flatMap.mpr ⟨e,hs e i,j⟩)
  exact (tiles.2.2 x hs').2

private theorem parse {l r : List P} {b c : P} {xs ys : List P}
    (hl : ∀ z ∈ l, fresh z) (hr : ∀ z ∈ r, fresh z)
    (he : l ++ embed b :: xs = r ++ embed c :: ys) :
    l = r ∧ b = c ∧ xs = ys := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil =>
      obtain ⟨e,f⟩ := List.cons.inj he
      exact ⟨rfl,embed_eq e,f⟩
    | cons a r =>
      have k := (List.cons.inj he).1
      exact False.elim (outside b (k.symm ▸ hr a (by simp)))
  | cons a l ih =>
    cases r with
    | nil =>
      have k := (List.cons.inj he).1
      exact False.elim (outside c (k ▸ hl a (by simp)))
    | cons u r =>
      obtain ⟨e,f⟩ := List.cons.inj he
      obtain ⟨i,j,k⟩ := ih (fun z hz => hl z (by simp [hz])) (r:=r)
        (fun z hz => hr z (by simp [hz])) f
      exact ⟨by rw [e,i],j,k⟩
theorem unique {d e : Plan} (hd : Valid d) (he : Valid e) (a : P) (xs ys : List P)
    (l : ∀ z ∈ trace a xs, z ∈ fixed) (r : ∀ z ∈ trace a ys, z ∈ fixed)
    (h : expand d a xs = expand e a ys) :
    xs = ys ∧ ∀ z ∈ trace a xs, route d z = route e z := by
  induction xs generalizing a ys with
  | nil =>
    cases ys with
    | nil => simp [trace]
    | cons b ys => simp [expand] at h
  | cons b xs ih =>
    cases ys with
    | nil => simp [expand] at h
    | cons c ys =>
      rw [expand,expand] at h
      simp only [trace,List.mem_append] at l r
      obtain ⟨u,v,w⟩ := parse (inside hd (a:=a) (b:=b) (fun z hz => l z (.inl hz)))
        (inside he (a:=a) (b:=c) (fun z hz => r z (.inl hz))) h
      subst c
      obtain ⟨i,j⟩ := ih b ys (fun z hz => l z (.inr hz)) (fun z hz => r z (.inr hz)) w
      refine ⟨by rw [i],?_⟩
      intro z hz
      rw [trace,List.mem_append] at hz
      rcases hz with hz|hz
      · by_cases ha : a.2 < 10 <;> by_cases hb : b.2 < 10 <;>
          simp [links,mark,ha,hb] at hz u
        · subst z; exact u
        · subst z; exact u
      · exact j z hz

theorem recover {n : Nat} {d e : Plan} {a : P} {xs ys : List P}
    (hd : Valid d) (he : Valid e) (l : Fits n a xs) (r : Fits n a ys)
    (h : expand d a xs = expand e a ys) : d = e ∧ xs = ys := by
  obtain ⟨i,j⟩ := unique hd he a xs ys (fun _ hx => l.2.2.2.mem_iff.mp hx)
    (fun _ hx => r.2.2.2.mem_iff.mp hx) h
  refine ⟨hd.2.2.symm.trans (Eq.trans ?_ he.2.2),i⟩
  exact List.map_congr_left (fun _ hz =>
    j _ (l.2.2.2.mem_iff.mpr (List.mem_of_mem_take hz)))

theorem last_expand (d : Plan) (a : P) (xs : List P) :
    (embed a :: expand d a xs).getLast? = (a :: xs).getLast?.map embed := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih =>
    rw [expand,←List.cons_append]
    rw [List.getLast?_append,List.getLast?_cons_cons,ih b, List.getLast?_cons]; rfl

#print axioms recover
#print axioms last_expand
end Weave


