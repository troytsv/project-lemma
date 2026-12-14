module

public import SevenSeeds

@[expose] public section

namespace Splice.Windows

def Cross (d : Nat) (t : List Edge) : Prop :=
  (∀ e ∈ t, (e.1.1 = 1 → e.2.1 = 3) ∧ (e.2.1 = 1 → e.1.1 = 3)) ∧
  (∀ i : Fin 6, (1,d+i.val) ∈ t.flatMap word) ∧
  ∀ x ∈ t.flatMap word, x.1 ≠ 5

instance (d : Nat) (t : List Edge) : Decidable (Cross d t) := by unfold Cross; infer_instance

def inside (d w x : Nat) : Prop := d ≤ x ∧ x < d+w
instance (d w x : Nat) : Decidable (inside d w x) := by unfold inside; infer_instance

def contact (d w : Nat) (a b : P) : Prop :=
  (inside d w a.2 → a.1 = 1 → b.1 = 3) ∧
  (inside d w b.2 → b.1 = 1 → a.1 = 3)

def chain (d w : Nat) (a : P) : List P → Prop
  | [] => ¬inside d w a.2
  | b :: bs => contact d w a b ∧ chain d w b bs

theorem lift_col (d w : Nat) (a : P) :
    inside d (w+6) (emb d a).2 ↔ inside d w a.2 := by
  simp only [inside,emb]
  split <;> omega

theorem grow_chain {d w : Nat} {a : P} {xs : List P} (h : chain d w a xs)
    (sig : ∀ e ∈ trace d a xs, (e.1.1 = 1 → e.2.1 = 3) ∧ (e.2.1 = 1 → e.1.1 = 3)) :
    chain d (w+6) (emb d a) (grow d a xs) := by
  induction xs generalizing a with
  | nil => simpa only [grow,chain,lift_col] using h
  | cons b xs ih =>
    rw [chain] at h
    simp only [trace,List.mem_append] at sig
    have tail := ih h.2 (fun e he => sig e (.inr he))
    have old : contact d (w+6) (emb d a) (emb d b) := by
      simp only [contact,lift_col]
      exact h.1
    have edge (u v : P) (e : (u,v) ∈ mark d a b) :=
      sig (u,v) (.inl e)
    by_cases u : a.2 < d <;> by_cases v : b.2 < d
    · simpa [grow,extra,mark,u,v,chain] using And.intro old tail
    · obtain ⟨ab,ba⟩ := edge a b (by simp [mark,u,v])
      simp only [grow,extra,mark,ite_eq_left u,ite_eq_right v,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,word,List.cons_append,List.nil_append,chain]
      exact ⟨⟨fun _ => ab,fun _ => ba⟩,⟨fun _ => ba,fun _ => ab⟩,⟨fun _ => ab,fun _ => ba⟩,tail⟩
    · obtain ⟨ba,ab⟩ := edge b a (by simp [mark,u,v])
      simp only [grow,extra,mark,ite_eq_right u,ite_eq_left v,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,word,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append,chain]
      exact ⟨⟨fun _ => ab,fun _ => ba⟩,⟨fun _ => ba,fun _ => ab⟩,⟨fun _ => ab,fun _ => ba⟩,tail⟩
    · simpa [grow,extra,mark,u,v,chain] using And.intro old tail

def Layout (n w d : Nat) (a : P) (xs : List P) : Prop :=
  Fits 7 n d 36 a xs ∧ (a :: xs).length = 6*n ∧ Cross d (trace d a xs) ∧
  ¬inside d w a.2 ∧ chain d w a xs ∧
  (∀ c, inside d w c → (1,c) ∈ a :: xs) ∧
  ∀ x ∈ a :: xs, inside d w x.2 → x.1 ≠ 5

theorem extend {n w d : Nat} {a : P} {xs : List P} (h : Layout n w d a xs) :
    Layout (n+6) (w+6) d (emb d a) (grow d a xs) := by
  obtain ⟨f,len,cross,out,ch,b,five⟩ := h
  obtain ⟨newfit,newlen⟩ := insert f
  obtain ⟨_,tr,p⟩ := grow_ok d a xs f.2.2.1 f.2.2.2.2.1
  have perm : (emb d a :: grow d a xs).Perm
      ((a :: xs).map (emb d) ++ (trace d a xs).flatMap word) := p.cons _
  refine ⟨newfit,?_,tr.symm ▸ cross,fun h => out ((lift_col _ _ _).mp h),
    grow_chain ch cross.1,?_,?_⟩
  · rw [List.length_cons] at len ⊢
    omega
  · intro j hj
    apply perm.mem_iff.mpr
    apply List.mem_append.mpr
    unfold inside at hj
    by_cases k : j < d+6
    · right
      have hb := cross.2.1 ⟨j-d,by omega⟩
      change (1,d+(j-d)) ∈ _ at hb
      rwa [show d+(j-d)=j by omega] at hb
    · left
      apply List.mem_map.mpr
      refine ⟨(1,j-6),b _ (by unfold inside; omega),?_⟩
      simp only [emb,Prod.mk.injEq,true_and]
      split <;> omega
  · intro x hx hi
    rcases List.mem_append.mp (perm.mem_iff.mp hx) with left|right
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp left
      exact five y hy ((lift_col d w y).mp hi)
    · exact cross.2.2 _ right

theorem start {n d : Nat} {a : P} {xs : List P} (f : Fits 7 n d 36 a xs)
    (len : (a :: xs).length = 6*n) (c : Cross d (trace d a xs)) :
    Layout n 0 d a xs := by
  have nil (j) : ¬inside d 0 j := by unfold inside; omega
  have ch (p : P) (ys : List P) : chain d 0 p ys := by
    induction ys generalizing p with
    | nil => exact nil _
    | cons b bs ih => exact ⟨⟨fun h => (nil _ h).elim,fun h => (nil _ h).elim⟩,ih b⟩
  exact ⟨f,len,c,nil _,ch a xs,fun _ h => (nil _ h).elim,fun _ _ h => (nil _ h).elim⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
theorem initial (n : Nat) (lo : 10 ≤ n) (hi : n < 16) :
    ∃ d a xs, Layout n 0 d a xs := by
  have e : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,start ok7_10.1 ok7_10.2 (by decide +kernel)⟩
  · exact ⟨_,_,_,start ok7_11.1 ok7_11.2 (by decide +kernel)⟩
  · exact ⟨_,_,_,start ok7_12.1 ok7_12.2 (by decide +kernel)⟩
  · exact ⟨_,_,_,start ok7_13.1 ok7_13.2 (by decide +kernel)⟩
  · exact ⟨_,_,_,start ok7_14.1 ok7_14.2 (by decide +kernel)⟩
  · exact ⟨_,_,_,start ok7_15.1 ok7_15.2 (by decide +kernel)⟩

theorem build (n q : Nat) (lo : 10 ≤ n) (hi : n < 16) :
    ∃ d a xs, Layout (n+6*q) (6*q) d a xs := by
  induction q with
  | zero => simpa using initial n lo hi
  | succ q ih =>
    obtain ⟨d,a,xs,h⟩ := ih
    exact ⟨_,_,_,by simpa only [Nat.mul_succ,← Nat.add_assoc] using extend h⟩
#print axioms build
end Splice.Windows
