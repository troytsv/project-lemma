/- Traverse a finite connected graph of degree two. The first repetition gives
   a simple cycle. Its vertices have no neighbours outside the cycle. -/
module

public import Proof.Circuit

@[expose] public section

namespace Thin

variable {V : Type}

private theorem ring_walk (D : V → Prop) (E : V → V → Prop)
    (start : ∃ x, D x)
    (rev : ∀ ⦃x y⦄, E x y → E y x)
    (inside : ∀ ⦃x y⦄, E x y → D x)
    (degree : ∀ ⦃x⦄, D x → ∃ y z, y ≠ z ∧ ∀ u, E x u ↔ u = y ∨ u = z) :
    ∃ f : Nat → V, (∀ i, E (f i) (f (i+1))) ∧ (∀ i, f i ≠ f (i+2)) := by
  obtain ⟨x,hx⟩ := start
  obtain ⟨y,_,_,adj⟩ := degree hx
  have turn (a b : V) : ∃ c, E a b → E b c ∧ a ≠ c := by
    by_cases h : E a b
    · obtain ⟨u,v,ne,hb⟩ := degree (inside (rev h))
      by_cases e : a = u
      · exact ⟨v,fun _ => ⟨(hb v).2 (.inr rfl),fun t => ne (e.symm.trans t)⟩⟩
      exact ⟨u,fun _ => ⟨(hb u).2 (.inl rfl),e⟩⟩
    exact ⟨x,fun e => False.elim (h e)⟩
  let g (a b : V) := Classical.choose (turn a b)
  have step (a b : V) : E a b → E b (g a b) ∧ a ≠ g a b :=
    Classical.choose_spec (turn a b)
  let p : Nat → V × V := Nat.rec (motive := fun _ => V × V) (x,y)
    (fun _ q => (q.2,g q.1 q.2))
  have walk (i : Nat) : E (p i).1 (p i).2 := by
    induction i with
    | zero => exact (adj y).2 (.inl rfl)
    | succ i ih => exact (step _ _ ih).1
  exact ⟨fun i => (p i).1,walk,fun i => (step _ _ (walk i)).2⟩

private theorem ring_first (P : Nat → Prop) (n : Nat) (bound : ∃ i, i ≤ n ∧ P i) :
    ∃ j, P j ∧ ∀ k, k < j → ¬ P k := by
  induction n with
  | zero =>
    obtain ⟨i,hi,pi⟩ := bound
    exact ⟨i,pi,fun k hk => False.elim (by omega)⟩
  | succ n ih =>
    by_cases b : ∃ i, i ≤ n ∧ P i
    · exact ih b
    obtain ⟨i,hi,pi⟩ := bound
    exact ⟨i,pi,fun k hk pk => b ⟨k,by omega,pk⟩⟩

private theorem ring_segment (E : V → V → Prop)
    (rev : ∀ ⦃x y⦄, E x y → E y x)
    (irr : ∀ ⦃x⦄, ¬ E x x)
    (f : Nat → V) (walk : ∀ i, E (f i) (f (i+1))) (turn : ∀ i, f i ≠ f (i+2))
    (rep : ∃ a b, a < b ∧ f a = f b) :
    ∃ A : Trace V, 3 ≤ A.n ∧ ∀ x y, A.Edge x y → E x y := by
  obtain ⟨a,b,ab,eq⟩ := rep
  obtain ⟨j,⟨i,ij,ret⟩,first⟩ :=
    ring_first (fun v => ∃ u, u < v ∧ f u = f v) b ⟨b,Nat.le_refl b,a,ab,eq⟩
  have long : 3 ≤ j-i := by
    have one : j ≠ i+1 := by
      intro h
      have e := walk i
      rw [h] at ret
      rw [← ret] at e
      exact irr e
    have two : j ≠ i+2 := fun h => turn i (ret.trans (congrArg f h))
    omega
  let A : Trace V := {
    n := j-i
    f := fun k => f (i+k)
    pos := by omega
    unique := by
      intro u v hu hv h
      by_cases lt : u < v
      · exact False.elim (first (i+v) (by omega) ⟨i+u,by omega,h⟩)
      by_cases gt : v < u
      · exact False.elim (first (i+u) (by omega) ⟨i+v,by omega,h.symm⟩)
      omega
  }
  have forward (u : Nat) : E (A.f u) (A.f (u+1)) := walk (i+u)
  have close : E A.last A.first := by
    change E (f (i+(j-i-1))) (f (i+0))
    rw [Nat.add_zero,ret]
    have e := walk (i+(j-i-1))
    rwa [show i+(j-i-1)+1 = j by omega] at e
  refine ⟨A,long,?_⟩
  intro u v e
  rcases e.split with ⟨k,l,_,_,h,rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases h with t | t
    · rw [← t]
      exact forward k
    rw [← t]
    exact rev (forward l)
  · exact rev close
  exact close

private theorem ring_neighbours {A : Trace V} (long : 3 ≤ A.n) {x : V} (hx : A.Has x) :
    ∃ y z, y ≠ z ∧ A.Edge x y ∧ A.Edge x z := by
  obtain ⟨i,hi,rfl⟩ := hx
  have indices : ∃ p q, p < A.n ∧ q < A.n ∧ p ≠ q ∧ Around A.n i p ∧ Around A.n i q := by
    unfold Around Beside
    by_cases z : i = 0
    · exact ⟨A.n-1,1,by omega,by omega,by omega,by omega,by omega⟩
    by_cases t : i+1 = A.n
    · exact ⟨i-1,0,by omega,by omega,by omega,by omega,by omega⟩
    exact ⟨i-1,i+1,by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨p,q,hp,hq,ne,ip,iq⟩ := indices
  exact ⟨A.f p,A.f q,fun h => ne (A.unique hp hq h),
    ⟨i,p,hi,hp,ip,rfl,rfl⟩,⟨i,q,hi,hq,iq,rfl,rfl⟩⟩

theorem ordered_ring (D : V → Prop) (E : V → V → Prop)
    (start : ∃ x, D x)
    (small : ∃ N : Nat, ∀ f : Nat → V, (∀ i, i < N → D (f i)) →
      ∃ i j, i < j ∧ j < N ∧ f i = f j)
    (rev : ∀ ⦃x y⦄, E x y → E y x)
    (inside : ∀ ⦃x y⦄, E x y → D x)
    (irr : ∀ ⦃x⦄, ¬ E x x)
    (degree : ∀ ⦃x⦄, D x → ∃ y z, y ≠ z ∧ ∀ u, E x u ↔ u = y ∨ u = z)
    (conn : ∀ P : V → Prop, (∀ ⦃x y⦄, E x y → (P x ↔ P y)) →
      ∀ ⦃x y⦄, D x → D y → (P x ↔ P y)) :
    ∃ A : Trace V, 3 ≤ A.n ∧ (∀ x, A.Has x ↔ D x) ∧ (∀ x y, A.Edge x y ↔ E x y) := by
  obtain ⟨f,walk,turn⟩ := ring_walk D E start rev inside degree
  obtain ⟨_,pigeon⟩ := small
  obtain ⟨i,j,lt,_,eq⟩ := pigeon f (fun k _ => inside (walk k))
  obtain ⟨A,long,sound⟩ := ring_segment E rev irr f walk turn ⟨i,j,lt,eq⟩
  have full {x y : V} (hx : A.Has x) (e : E x y) : A.Edge x y := by
    obtain ⟨a,b,ne,ea,eb⟩ := ring_neighbours long hx
    obtain ⟨u,v,_,adj⟩ := degree (inside e)
    have order : (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
      rcases (adj a).1 (sound _ _ ea) with au | av <;>
        rcases (adj b).1 (sound _ _ eb) with bu | bv
      · exact False.elim (ne (au.trans bu.symm))
      · exact .inl ⟨au,bv⟩
      · exact .inr ⟨av,bu⟩
      exact False.elim (ne (av.trans bv.symm))
    have hit : y = a ∨ y = b := by
      rcases order with ⟨au,bv⟩ | ⟨av,bu⟩
      · rw [au,bv]
        exact (adj y).1 e
      rw [av,bu]
      exact ((adj y).1 e).symm
    rcases hit with h | h
    · rw [h]
      exact ea
    rw [h]
    exact eb
  have stable : ∀ ⦃x y⦄, E x y → (A.Has x ↔ A.Has y) := by
    intro x y e
    exact ⟨fun hx => (full hx e).right,fun hy => (full hy (rev e)).right⟩
  have cover {x : V} (dx : D x) : A.Has x :=
    (conn A.Has stable (inside (sound _ _ A.close)) dx).1 A.begin_mem
  refine ⟨A,long,?_,fun x y => ⟨sound x y,fun e => full (cover (inside e)) e⟩⟩
  intro x
  refine ⟨?_,cover⟩
  intro hx
  obtain ⟨_,_,_,e,_⟩ := ring_neighbours long hx
  exact inside (sound _ _ e)

end Thin
