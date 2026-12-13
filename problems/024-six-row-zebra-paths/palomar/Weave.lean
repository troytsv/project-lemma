module

public import Insert

@[expose] public section

-- Parameterized form of the twelve-column insertion in Cut and Insert.
namespace Weave
open Strip
abbrev Plan := List (List P)

def route (d : Plan) (e : Edge) : List P :=
  if e = ((0, 9), (2, 12)) then d[0]?.getD [] else
  if e = ((2, 8), (5, 10)) then d[1]?.getD [] else
  if e = ((5, 8), (3, 11)) then d[2]?.getD [] else
  if e = ((2, 9), (5, 11)) then d[3]?.getD [] else
  if e = ((0, 8), (2, 11)) then d[4]?.getD [] else
  word e

def links (d : Plan) (a b : P) :=
  if a.2 < 10 then (mark a b).flatMap (route d) else ((mark a b).flatMap (route d)).reverse

def expand (d : Plan) (a : P) : List P → List P
  | [] => []
  | b :: bs => links d a b ++ embed b :: expand d b bs

def seamOK (d : Plan) (a b : P) : Prop :=
  legal (embed a) (links d a b ++ [embed b]) = true ∧
  trace (embed a) (links d a b ++ [embed b]) = mark a b

instance (d : Plan) (a b : P) : Decidable (seamOK d a b) := by unfold seamOK; infer_instance

def Valid (d : Plan) : Prop :=
  (∀ e ∈ fixed, seamOK d e.1 e.2 ∧ seamOK d e.2 e.1) ∧
  (fixed.flatMap (route d)).Perm strip ∧ (fixed.take 5).map (route d) = d

instance (d : Plan) : Decidable (Valid d) := by unfold Valid; infer_instance
variable {d : Plan}

theorem seam_valid (hd : Valid d) (a b : P) (s : step a b = true) (h : ∀ e ∈ mark a b, e ∈ fixed) :
    seamOK d a b := by
  by_cases u : a.2 < 10 <;> by_cases v : b.2 < 10
  · simp [seamOK,links,mark,embed,trace,legal,u,v]
    exact s
  · exact (hd.1 (a,b) (h _ (by simp [mark,u,v]))).1
  · exact (hd.1 (b,a) (h _ (by simp [mark,u,v]))).2
  · have ua : ¬ a.2 + 12 < 10 := by omega
    have vb : ¬ b.2 + 12 < 10 := by omega
    simp [seamOK,links,mark,embed,trace,legal,u,v,step,ua,vb]
    simp [step] at s
    omega

theorem expand_ok (hd : Valid d) (a : P) (xs : List P) (h : legal a xs = true)
    (cov : ∀ e ∈ trace a xs, e ∈ fixed) :
    legal (embed a) (expand d a xs) = true ∧
    trace (embed a) (expand d a xs) = trace a xs ∧
    (expand d a xs).Perm (xs.map embed ++ (trace a xs).flatMap (route d)) := by
  induction xs generalizing a with
  | nil => simp [expand,trace,legal]
  | cons b xs ih =>
    simp only [legal,Bool.and_eq_true] at h
    simp only [trace,List.mem_append] at cov
    obtain ⟨s,t⟩ := seam_valid hd a b h.1 (fun e he => cov e (.inl he))
    obtain ⟨u,v,w⟩ := ih b h.2 (fun e he => cov e (.inr he))
    obtain ⟨i,j⟩ := glue (embed a) (embed b) (links d a b) (expand d b xs) s u
    refine ⟨i,?_,?_⟩
    · rw [expand,j,t,v,trace]
    · have k : (links d a b).Perm ((mark a b).flatMap (route d)) := by
        unfold links
        split
        · exact List.Perm.refl _
        · exact List.reverse_perm _
      rw [expand,trace,List.flatMap_append,List.map_cons,List.cons_append]
      exact (k.append (w.cons (embed b))).trans
        (List.perm_middle.trans ((List.perm_append_comm_assoc _ _ _).cons _))

theorem insert_plan (hd : Valid d) {n : Nat} {a : P} {xs : List P} (h : Fits n a xs) :
    Fits (n+12) (embed a) (expand d a xs) ∧ (expand d a xs).length = xs.length + 72 ∧
    trace (embed a) (expand d a xs) = trace a xs ∧
    (embed a :: expand d a xs).Perm ((a :: xs).map embed ++ strip) := by
  obtain ⟨bounds,nd,ok,sig⟩ := h
  obtain ⟨l,t,p⟩ := expand_ok hd a xs ok (fun _ hu => sig.mem_iff.mp hu)
  have q : (embed a :: expand d a xs).Perm ((a :: xs).map embed ++ strip) :=
    (p.trans (((sig.flatMap_right (route d)).trans hd.2.1).append_left _)).cons _
  obtain ⟨unique,size,inside⟩ := tiles
  have wide : 10 ≤ n := by
    have ht : ((0,9),(2,12)) ∈ trace a xs := sig.mem_iff.mpr (by decide)
    suffices (0,9) ∈ a :: xs by exact (bounds _ this).2
    clear nd ok sig bounds l t p q
    induction xs generalizing a with
    | nil => simp [trace] at ht
    | cons b bs ih =>
      rw [trace,List.mem_append] at ht
      rcases ht with h | h
      · unfold mark at h
        split at h <;> split at h <;> simp at h
        all_goals simp [← h.1]
      · exact List.mem_cons.mpr (.inr (ih h))
  refine ⟨⟨?_,q.nodup_iff.mpr ?_,l,t ▸ sig⟩,?_,t,q⟩
  · intro x hx
    rcases List.mem_append.mp (q.mem_iff.mp hx) with m | m
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
      obtain ⟨r,c⟩ := bounds y hy
      refine ⟨r,?_⟩
      simp only [embed]
      split <;> omega
    · obtain ⟨r,_,c⟩ := inside x m
      exact ⟨r,by omega⟩
  · apply List.nodup_append.mpr
    refine ⟨List.Pairwise.map embed ?_ nd,unique,?_⟩
    · rintro ⟨u,v⟩ ⟨w,z⟩ h
      simp only [embed,ne_eq,Prod.mk.injEq] at h ⊢
      split <;> split <;> omega
    · intro x hx y hy eq
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
      subst y
      have hi := (inside _ hy).2
      simp only [embed] at hi
      split at hi <;> omega
  · have len := q.length_eq
    simp only [List.length_append,List.length_cons,List.length_map,size] at len
    omega

end Weave
