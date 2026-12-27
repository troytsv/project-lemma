module

public import Lemma034.CostBits

@[expose] public section

namespace Chomp.Loom.Cost

/-- Exact input volume bound for the explicit edge list, also for no vertices. -/
theorem input_volume (a : Input) :
    vol a ≤ a.vertices + 2*a.vertices*a.edges.length := by
  have h (l : List (Nat × Nat)) (g : ∀ p ∈ l, p.1<a.vertices ∧ p.2<a.vertices) :
      mass l ≤ 2*a.vertices*l.length := by
    induction l with
    | nil => simp
    | cons p l ih =>
      have := g p List.mem_cons_self
      have := ih (fun q e => g q (List.mem_cons_of_mem _ e))
      rw [mass_cons,List.length_cons,Nat.mul_succ]
      change 1 + (p.1+p.2) + mass l ≤ _
      omega
  exact Nat.add_le_add_left (h a.edges (fun p hp => ⟨(a.valid p hp).1,(a.valid p hp).2.1⟩)) _

/- Expose the charge at every node separately. The head is the present
   call. Child lists are concatenated in evaluation order. A traversal
   lists all elements, and a loop lists its initializer and every step. -/
def record {X A : Type} [Volume X] [Volume A] (f : X → A) (children : X → List Nat) :=
  fun x => (1 + vol x + vol (f x)) :: children x

inductive Calls : {D E : Type} → [Volume D] → [Volume E] →
    (D → E) → (D → List Nat) → Prop
  | atom {D E : Type} [Volume D] [Volume E] {f : D → E} :
      Atom f → Calls f (record f (fun _ => []))
  | seq {D E F : Type} [Volume D] [Volume E] [Volume F]
      {f : D → E} {g : E → F} {u v} :
      Calls f u → Calls g v →
      Calls (fun x => g (f x))
        (record (fun x => g (f x)) (fun x => u x ++ v (f x)))
  | pair {D E F : Type} [Volume D] [Volume E] [Volume F]
      {f : D → E} {g : D → F} {u v} :
      Calls f u → Calls g v →
      Calls (fun x => (f x,g x))
        (record (fun x => (f x,g x)) (fun x => u x ++ v x))
  | walk {D E F : Type} [Volume D] [Volume E] [Volume F]
      {f : D × E → F} {u} :
      Calls f u →
      Calls (fun p : D × List E => p.2.map (fun a => f (p.1,a)))
        (record (fun p => p.2.map (fun a => f (p.1,a)))
          (fun p => p.2.flatMap (fun a => u (p.1,a))))
  | loop {D E : Type} [Volume D] [Volume E] {s : D → E} {f : D × Nat × E → E}
      {u v} (a : D → Nat → E) :
      Calls s u → Calls f v → (∀ x, a x 0 = s x) →
      (∀ x i, a x (i+1) = f (x,i,a x i)) →
      Calls (fun p : D × Nat => a p.1 p.2) (record (fun p => a p.1 p.2)
        (fun p => u p.1 ++ (List.range p.2).flatMap (fun i => v (p.1,i,a p.1 i))))

def Tally (l : List Nat) (n : Nat) := l.sum = n ∧ ∀ k ∈ l, 0 < k

private theorem joinLists {l r : List Nat} {m n : Nat}
    (a : Tally l m) (b : Tally r n) : Tally (l ++ r) (m+n) := by
  refine ⟨by rw [List.sum_append,a.1,b.1],?_⟩
  intro k h
  exact (List.mem_append.mp h).elim (a.2 k) (b.2 k)

private theorem groupLists {D : Type} {u : D → List Nat} {v : D → Nat}
    (xs : List D) (h : ∀ x, Tally (u x) (v x)) :
    Tally (xs.flatMap u) (xs.map v).sum := by
  induction xs with
  | nil => exact ⟨rfl,by simp⟩
  | cons a l ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons]
    exact joinLists (h a) ih

variable {X A : Type} [Volume X] [Volume A] {f : X → A} {t : X → Nat}

private theorem root {l : X → List Nat} (x : X) (e : Tally (l x) (t x)) :
    Tally (record f l x) (bill f t x) := by
  refine ⟨by rw [record,List.sum_cons,e.1,bill],?_⟩
  intro k h
  rcases List.mem_cons.mp h with rfl|m
  · omega
  exact e.2 k m

theorem Program.calls (h : Program f t) :
    ∃ l, Calls f l ∧ ∀ x, Tally (l x) (bill f t x) := by
  induction h with
  | atom p => exact ⟨_,.atom p,fun x => root x ⟨rfl,by simp⟩⟩
  | seq _ _ a b =>
    obtain ⟨_,c,h⟩ := a
    obtain ⟨_,d,k⟩ := b
    exact ⟨_,.seq c d,fun x => root x (joinLists (h x) (k _))⟩
  | pair _ _ a b =>
    obtain ⟨_,c,h⟩ := a
    obtain ⟨_,d,k⟩ := b
    exact ⟨_,.pair c d,fun x => root x (joinLists (h x) (k x))⟩
  | walk _ a =>
    obtain ⟨_,c,h⟩ := a
    exact ⟨_,.walk c,fun p => root p (groupLists p.2 (fun y => h (p.1,y)))⟩
  | loop a _ _ s e b d =>
    obtain ⟨_,c,h⟩ := b
    obtain ⟨_,q,k⟩ := d
    exact ⟨_,.loop a c q s e,fun p => root p (joinLists (h p.1)
      (groupLists (List.range p.2) (fun i => k (p.1,i,a p.1 i))))⟩

theorem Tally.count {l : List Nat} {n : Nat} (d : Tally l n) : l.length ≤ n := by
  rw [← d.1]
  have h := d.2
  clear d
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have := h a List.mem_cons_self
    have := ih (fun b e => h b (List.mem_cons_of_mem a e))
    rw [List.length_cons,List.sum_cons]
    omega

theorem Tally.entry {l : List Nat} {n : Nat} (d : Tally l n) {i : Nat}
    (e : i ∈ l) : i ≤ n := by
  rw [← d.1]
  clear d
  induction l with
  | nil => cases e
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp e with rfl|h
    · omega
    have := ih h
    omega

theorem Tally.price {l : List Nat} {n m : Nat} (d : Tally l n) (bound : n ≤ m)
    {q : Nat → Nat} (h : Polynomial q) : (l.map q).sum ≤ m * q m := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_trans d.count bound))
  have e (y : Nat) (a : y ∈ l) : q y ≤ q m :=
    h.mono (Nat.le_trans (d.entry a) bound)
  clear d
  induction l with
  | nil => simp
  | cons a l ih =>
    have := e a List.mem_cons_self
    have := ih (fun b g => e b (List.mem_cons_of_mem a g))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Fix a single program and its calls before choosing a polynomial
    price for each call. Summing these prices still costs polynomially
    many units. An implementation of the primitive alphabet on a
    particular machine is a separate interpretation of this theorem. -/
theorem repricing :
    ∃ t l, Program (fun a : Input => instanceOf a.arena) t ∧
      Calls (fun a : Input => instanceOf a.arena) l ∧
      (∀ a, Tally (l a) (bill (fun g : Input => instanceOf g.arena) t a)) ∧
      ∀ q, Polynomial q → ∃ p, Polynomial p ∧
        ∀ a, ((l a).map q).sum ≤ p (a.vertices + a.edges.length) := by
  obtain ⟨t,p,r,h,b⟩ := polynomial_time
  obtain ⟨l,k,s⟩ := r.calls
  exact ⟨t,l,r,k,s,fun _ g => ⟨_,h.mul (g.comp h),fun a => (s a).price (b a) g⟩⟩


end Chomp.Loom.Cost
