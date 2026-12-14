module

public import Std

@[expose] public section


/- The trace and permutation proof generalizes the strip method of Project Lemma 024,
   Cut.lean and Insert.lean. Here the cut, height and number of inserts are free.
   Each crossing is replaced by exactly three jumps. -/
namespace Splice
abbrev P := Nat × Nat
abbrev Edge := P × P
def word (e : Edge) : List P := [e.2, (e.1.1, e.1.2 + 6)]

def emb (d : Nat) (a : P) : P := (a.1, if a.2 < d then a.2 else a.2+6)
def mark (d : Nat) (a b : P) : List Edge :=
  if a.2 < d then (if b.2 < d then [] else [(a,b)])
  else (if b.2 < d then [(b,a)] else [])

def extra (d : Nat) (a b : P) : List P :=
  if a.2 < d then (mark d a b).flatMap word else ((mark d a b).flatMap word).reverse

def step (a b : P) : Bool :=
  decide (((a.1+2=b.1 ∨ b.1+2=a.1) ∧ (a.2+3=b.2 ∨ b.2+3=a.2)) ∨
          ((a.1+3=b.1 ∨ b.1+3=a.1) ∧ (a.2+2=b.2 ∨ b.2+2=a.2)))

def legal (a : P) : List P → Bool
  | [] => true
  | b :: bs => step a b && legal b bs

def trace (d : Nat) (a : P) : List P → List Edge
  | [] => []
  | b :: bs => mark d a b ++ trace d b bs

def grow (d : Nat) (a : P) : List P → List P
  | [] => []
  | b :: bs => extra d a b ++ emb d b :: grow d b bs

def seam (d : Nat) (a b : P) : Prop :=
  legal (emb d a) (extra d a b ++ [emb d b]) = true ∧
  trace d (emb d a) (extra d a b ++ [emb d b]) = mark d a b

instance (d : Nat) (a b : P) : Decidable (seam d a b) := by unfold seam; infer_instance

def Good (d : Nat) (e : Edge) : Prop := seam d e.1 e.2 ∧ seam d e.2 e.1
instance (d : Nat) (e : Edge) : Decidable (Good d e) := by unfold Good; infer_instance

theorem splice (d : Nat) (a b : P) (s : step a b = true)
    (h : ∀ e ∈ mark d a b, Good d e) : seam d a b := by
  by_cases u : a.2 < d <;> by_cases v : b.2 < d
  · simp [seam,extra,mark,emb,trace,legal,u,v]
    exact s
  · exact (h (a,b) (by simp [mark,u,v])).1
  · exact (h (b,a) (by simp [mark,u,v])).2
  · have ua : ¬ a.2 + 6 < d := by omega
    have vb : ¬ b.2 + 6 < d := by omega
    simp [seam,extra,mark,emb,trace,legal,u,v,step,ua,vb]
    simp [step] at s
    omega

theorem glue (d : Nat) (a b : P) (w xs : List P) (hw : legal a (w ++ [b]) = true)
    (hx : legal b xs = true) :
    legal a (w ++ b :: xs) = true ∧ trace d a (w ++ b :: xs) =
      trace d a (w ++ [b]) ++ trace d b xs := by
  induction w generalizing a with
  | nil => simp [legal,trace,hx] at hw ⊢; exact hw
  | cons c w ih =>
    simp only [List.cons_append,legal,Bool.and_eq_true] at hw
    obtain ⟨i,j⟩ := ih c hw.2
    simp [trace,legal,hw.1,i,j]

theorem grow_ok (d : Nat) (a : P) (xs : List P) (h : legal a xs = true)
    (hit : ∀ e ∈ trace d a xs, Good d e) :
    legal (emb d a) (grow d a xs) = true ∧
    trace d (emb d a) (grow d a xs) = trace d a xs ∧
    (grow d a xs).Perm (xs.map (emb d) ++ (trace d a xs).flatMap word) := by
  induction xs generalizing a with
  | nil => simp [grow,trace,legal]
  | cons b xs ih =>
    simp only [legal,Bool.and_eq_true] at h
    simp only [trace,List.mem_append] at hit
    obtain ⟨s,t⟩ := splice d a b h.1 (fun e he => hit e (.inl he))
    obtain ⟨u,v,w⟩ := ih b h.2 (fun e he => hit e (.inr he))
    obtain ⟨i,j⟩ := glue d (emb d a) (emb d b) (extra d a b) (grow d b xs) s u
    refine ⟨i,?_,?_⟩
    · rw [grow,j,t,v,trace]
    · have k : (extra d a b).Perm ((mark d a b).flatMap word) := by
        unfold extra
        split
        · exact List.Perm.refl _
        · exact List.reverse_perm _
      rw [grow,trace,List.flatMap_append,List.map_cons,List.cons_append]
      exact (k.append (w.cons (emb d b))).trans
        (List.perm_middle.trans ((List.perm_append_comm_assoc _ _ _).cons _))

def Fits (r n d k : Nat) (a : P) (xs : List P) : Prop :=
  (∀ x ∈ a :: xs, x.1 < r ∧ x.2 < n) ∧
  (a :: xs).Nodup ∧ legal a xs = true ∧ d ≤ n ∧
  (∀ e ∈ trace d a xs, Good d e) ∧
  ((trace d a xs).flatMap word).Nodup ∧ ((trace d a xs).flatMap word).length = k ∧
  ∀ x ∈ (trace d a xs).flatMap word, x.1 < r ∧ d ≤ x.2 ∧ x.2 < d+6

instance (r n d k : Nat) (a : P) (xs : List P) : Decidable (Fits r n d k a xs) := by
  unfold Fits
  infer_instance

theorem insert {r n d k : Nat} {a : P} {xs : List P} (h : Fits r n d k a xs) :
    Fits r (n+6) d k (emb d a) (grow d a xs) ∧ (grow d a xs).length = xs.length+k := by
  obtain ⟨bounds,nd,ok,wide,sig,unique,size,inside⟩ := h
  obtain ⟨l,t,p⟩ := grow_ok d a xs ok sig
  have q : (emb d a :: grow d a xs).Perm
      ((a :: xs).map (emb d) ++ (trace d a xs).flatMap word) := p.cons _
  refine ⟨⟨?_,q.nodup_iff.mpr ?_,l,by omega,?_⟩,?_⟩
  · intro x hx
    rcases List.mem_append.mp (q.mem_iff.mp hx) with m | m
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
      obtain ⟨r,c⟩ := bounds y hy
      refine ⟨r,?_⟩
      simp only [emb]
      split <;> omega
    · obtain ⟨r,_,c⟩ := inside x m
      exact ⟨r,by omega⟩
  · apply List.nodup_append.mpr
    refine ⟨List.Pairwise.map (emb d) ?_ nd,unique,?_⟩
    · rintro ⟨u,v⟩ ⟨w,z⟩ h
      simp only [emb,ne_eq,Prod.mk.injEq] at h ⊢
      split <;> split <;> omega
    · intro x hx y hy eq
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
      subst y
      have hi := (inside _ hy).2
      simp only [emb] at hi
      split at hi <;> omega
  · rw [t]
    exact ⟨sig,unique,size,inside⟩
  · have len := q.length_eq
    simp only [List.length_append,List.length_cons,List.length_map,size] at len
    omega

theorem repeat_insert {r n d k : Nat} {a : P} {xs : List P} (h : Fits r n d k a xs) (q : Nat) :
    ∃ b ys, Fits r (n+6*q) d k b ys ∧ ys.length = xs.length + k*q := by
  induction q with
  | zero => exact ⟨a,xs,by simpa using h,by simp⟩
  | succ q ih =>
    obtain ⟨b,ys,f,len⟩ := ih
    obtain ⟨g,t⟩ := insert f
    refine ⟨emb d b,grow d b ys,?_,?_⟩
    · simpa [Nat.mul_succ,Nat.add_assoc] using g
    · rw [t,len,Nat.mul_succ,Nat.add_assoc]

#print axioms grow_ok
#print axioms repeat_insert
end Splice
