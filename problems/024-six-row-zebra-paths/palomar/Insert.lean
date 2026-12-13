module

public import Cut

@[expose] public section

namespace Strip

def Fits (n : Nat) (a : P) (xs : List P) : Prop :=
  (∀ x ∈ a :: xs, x.1 < 6 ∧ x.2 < n) ∧
  (a :: xs).Nodup ∧ legal a xs = true ∧ (trace a xs).Perm fixed

instance (n : Nat) (a : P) (xs : List P) : Decidable (Fits n a xs) := by
  unfold Fits
  infer_instance

theorem insert {n : Nat} {a : P} {xs : List P} (h : Fits n a xs) :
    Fits (n+12) (embed a) (grow a xs) ∧ (grow a xs).length = xs.length + 72 ∧
    trace (embed a) (grow a xs) = trace a xs ∧
    (embed a :: grow a xs).Perm ((a :: xs).map embed ++ strip) := by
  obtain ⟨bounds,nd,ok,sig⟩ := h
  obtain ⟨l,t,p⟩ := grow_ok a xs ok (fun _ hu => sig.mem_iff.mp hu)
  have q : (embed a :: grow a xs).Perm ((a :: xs).map embed ++ strip) :=
    (p.trans ((sig.flatMap_right word).append_left _)).cons _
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

theorem repeat_insert {n : Nat} {a : P} {xs : List P} (h : Fits n a xs) (q : Nat) :
    ∃ b ys, Fits (n + 12*q) b ys ∧ ys.length = xs.length + 72*q := by
  induction q with
  | zero => exact ⟨a,xs,by simpa using h,by simp⟩
  | succ q ih =>
    obtain ⟨b,ys,f,len⟩ := ih
    obtain ⟨g,k,_⟩ := insert f
    refine ⟨embed b,grow b ys,?_,?_⟩
    · simpa [Nat.mul_succ,Nat.add_assoc] using g
    · omega

#print axioms insert
#print axioms repeat_insert
end Strip
