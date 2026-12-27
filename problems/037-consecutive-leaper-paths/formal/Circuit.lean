/- A finite ordered listing. Its linear and cyclic adjacencies are different relations.
   A splice will be proved by giving a new listing, so disconnected components never
   suffice as witnesses. -/
module

@[expose] public section

namespace Thin

def Beside (i j : Nat) : Prop := i + 1 = j ∨ j + 1 = i
def Around (n i j : Nat) : Prop :=
  Beside i j ∨ (i = 0 ∧ j + 1 = n) ∨ (j = 0 ∧ i + 1 = n)
def Ends {V : Type} (a b u v : V) : Prop := (u = a ∧ v = b) ∨ (u = b ∧ v = a)

structure Trace (V : Type) where
  n : Nat
  f : Nat → V
  pos : 0 < n
  unique : ∀ ⦃i j⦄, i < n → j < n → f i = f j → i = j

namespace Trace

variable {V : Type} {A B : Trace V} {a b c d u v : V}

def first (A : Trace V) := A.f 0
def last (A : Trace V) := A.f (A.n-1)
def Has (A : Trace V) (u : V) : Prop := ∃ i, i < A.n ∧ A.f i = u
def Step (A : Trace V) (u v : V) : Prop :=
  ∃ i j, i < A.n ∧ j < A.n ∧ Beside i j ∧ A.f i = u ∧ A.f j = v
def Edge (A : Trace V) (u v : V) : Prop :=
  ∃ i j, i < A.n ∧ j < A.n ∧ Around A.n i j ∧ A.f i = u ∧ A.f j = v
def Apart (A B : Trace V) : Prop := ∀ ⦃x⦄, A.Has x → B.Has x → False

theorem begin_mem (A : Trace V) : A.Has A.first := ⟨0,A.pos,rfl⟩
theorem end_mem (A : Trace V) : A.Has A.last :=
  ⟨A.n-1,by have := A.pos; omega,rfl⟩

theorem Edge.left (e : A.Edge u v) : A.Has u := by
  obtain ⟨i,_,hi,_,_,eu,_⟩ := e
  exact ⟨i,hi,eu⟩

theorem Edge.symm (e : A.Edge u v) : A.Edge v u := by
  obtain ⟨i,j,hi,hj,h,eu,ev⟩ := e
  exact ⟨j,i,hj,hi,by unfold Around Beside at *; omega,ev,eu⟩

theorem Edge.right (e : A.Edge u v) : A.Has v := e.symm.left

theorem Step.symm (e : A.Step u v) : A.Step v u := by
  obtain ⟨i,j,hi,hj,h,eu,ev⟩ := e
  exact ⟨j,i,hj,hi,h.symm,ev,eu⟩

theorem Step.edge (e : A.Step u v) : A.Edge u v := by
  obtain ⟨i,j,hi,hj,h,eu,ev⟩ := e
  exact ⟨i,j,hi,hj,.inl h,eu,ev⟩

theorem close (A : Trace V) : A.Edge A.first A.last := by
  have := A.pos
  exact ⟨0,A.n-1,this,by omega,.inr (.inl ⟨rfl,by omega⟩),rfl,rfl⟩

theorem Edge.split (e : A.Edge u v) : A.Step u v ∨ Ends A.first A.last u v := by
  obtain ⟨i,j,hi,hj,h,rfl,rfl⟩ := e
  rcases h with h | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact .inl ⟨i,j,hi,hj,h,rfl,rfl⟩
  · exact .inr (.inl ⟨rfl,congrArg A.f (show j = A.n-1 by omega)⟩)
  · exact .inr (.inr ⟨congrArg A.f (show i = A.n-1 by omega),rfl⟩)

def offset (n i t : Nat) : Nat := if i + t < n then i + t else i + t - n
def readAt (n i : Nat) (rev : Bool) (t : Nat) : Nat :=
  if rev then offset n i (if t = 0 then 0 else n - t) else offset n i t

theorem offset_lt {n i t : Nat} (hi : i < n) (ht : t < n) : offset n i t < n := by
  unfold offset
  split <;> omega

theorem read_lt {n i t : Nat} (hi : i < n) (ht : t < n) (rev : Bool) :
    readAt n i rev t < n := by
  unfold readAt
  split
  · exact offset_lt hi (by split <;> omega)
  exact offset_lt hi ht

theorem offset_ring {n i x y : Nat} (hi : i < n) (hx : x < n) (hy : y < n) :
    Around n (offset n i x) (offset n i y) ↔ Around n x y := by
  unfold offset Around Beside
  split <;> split <;> omega

theorem read_ring {n i x y : Nat} (hi : i < n) (hx : x < n) (hy : y < n) (rev : Bool) :
    Around n (readAt n i rev x) (readAt n i rev y) ↔ Around n x y := by
  unfold readAt
  cases rev
  · exact offset_ring hi hx hy
  simp only [ite_true]
  rw [offset_ring hi (by split <;> omega) (by split <;> omega)]
  unfold Around Beside
  split <;> split <;> omega

theorem read_inj {n i x y : Nat} (_hi : i < n) (hx : x < n) (hy : y < n) (rev : Bool)
    (h : readAt n i rev x = readAt n i rev y) : x = y := by
  have aux (p q : Nat) (hp : p < n) (hq : q < n) (e : offset n i p = offset n i q) : p = q := by
    unfold offset at e
    split at e <;> split at e <;> omega
  unfold readAt at h
  split at h
  · have t := aux _ _ (by split <;> omega) (by split <;> omega) h
    split at t <;> split at t <;> omega
  exact aux _ _ hx hy h

theorem read_surj {n i j : Nat} (hi : i < n) (hj : j < n) (rev : Bool) :
    ∃ x, x < n ∧ readAt n i rev x = j := by
  let y := if i ≤ j then j-i else n+j-i
  have ly : y < n := by unfold y; split <;> omega
  have oy : offset n i y = j := by
    unfold offset y
    split <;> split <;> omega
  cases rev
  · exact ⟨y,ly,oy⟩
  refine ⟨if y = 0 then 0 else n-y,by split <;> omega,?_⟩
  simp only [readAt, ite_true]
  rw [← oy]
  congr 1
  split <;> split <;> omega

def start (A : Trace V) (i : Nat) (hi : i < A.n) (rev : Bool) : Trace V where
  n := A.n
  f t := A.f (readAt A.n i rev t)
  pos := A.pos
  unique _ _ hx hy e :=
    read_inj hi hx hy rev (A.unique (read_lt hi hx rev) (read_lt hi hy rev) e)

theorem start_has (i : Nat) (hi : i < A.n) (rev : Bool) :
    (A.start i hi rev).Has u ↔ A.Has u := by
  constructor
  · rintro ⟨j,hj,e⟩
    exact ⟨_,read_lt hi hj rev,e⟩
  rintro ⟨j,hj,e⟩
  obtain ⟨x,hx,ex⟩ := read_surj hi hj rev
  exact ⟨x,hx,(congrArg A.f ex).trans e⟩

theorem start_edge (i : Nat) (hi : i < A.n) (rev : Bool) :
    (A.start i hi rev).Edge u v ↔ A.Edge u v := by
  constructor
  · rintro ⟨x,y,hx,hy,d,e,f⟩
    exact ⟨_,_,read_lt hi hx rev,read_lt hi hy rev,(read_ring hi hx hy rev).2 d,e,f⟩
  rintro ⟨x,y,hx,hy,d,e,f⟩
  obtain ⟨p,hp,ep⟩ := read_surj hi hx rev
  obtain ⟨q,hq,eq⟩ := read_surj hi hy rev
  refine ⟨p,q,hp,hq,(read_ring hi hp hq rev).1 ?_,(congrArg A.f ep).trans e,(congrArg A.f eq).trans f⟩
  rwa [ep,eq]

theorem cut (e : A.Edge a b) : ∃ P : Trace V, P.n = A.n ∧ P.first = a ∧ P.last = b ∧
    (∀ u, P.Has u ↔ A.Has u) ∧ (∀ u v, P.Edge u v ↔ A.Edge u v) := by
  obtain ⟨i,j,hi,hj,h,rfl,rfl⟩ := e
  let rev := decide (i+1 = j ∨ (i+1 = A.n ∧ j = 0))
  refine ⟨A.start i hi rev,rfl,?_,?_,fun _ => start_has i hi rev,fun _ _ => start_edge i hi rev⟩
  · change A.f (readAt A.n i rev 0) = _
    simp [readAt,offset,hi]
  change A.f (readAt A.n i rev (A.n - 1)) = _
  apply congrArg A.f
  simp only [readAt,rev,decide_eq_true_eq]
  unfold Around Beside at h
  unfold offset
  split <;> repeat' first | omega | split

end Trace
end Thin
