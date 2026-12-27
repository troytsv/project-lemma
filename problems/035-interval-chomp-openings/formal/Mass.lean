import Rank

namespace Fixed
open JournalSix Interval

variable {a c x y b t l : Nat} {P Q R : Board} {f : Nat → Nat}

abbrev left (a c x : Nat) := remaining a c (init a c) x

open Classical in
theorem popEnd (P : Board) (n : Nat) :
    pop P 0 (n+1) = pop P 0 n + if P n then 1 else 0 := by
  rw [pop,ite_eq_left (Nat.zero_le _)]
  rfl

theorem pieces (e : ∀ z, P z ↔ Q z ∨ R z) (d : ∀ z, Q z → ¬R z) (n : Nat) :
    pop P 0 n = pop Q 0 n + pop R 0 n := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [popEnd,popEnd Q,popEnd R,ih]
    by_cases q : Q n
    · rw [ite_eq_left ((e _).mpr (.inl q)),ite_eq_left q,ite_eq_right (d _ q)]
      omega
    rw [ite_eq_right q]
    by_cases r : R n
    · rw [ite_eq_left ((e _).mpr (.inr r)),ite_eq_left r]; omega
    rw [ite_eq_right r,ite_eq_right (show ¬P n from fun h => ((e _).mp h).elim q r)]
    omega

theorem zeros (n : Nat) : pop (Hit a c x) 0 (x+n) = pop (S a c) 0 n := by
  classical
  induction n with
  | zero =>
    exact pop0 (fun _ _ bound h => absurd h.far (Nat.not_le.mpr bound))
  | succ n ih =>
    rw [← Nat.add_assoc,popEnd,ih,popEnd]
    have eq : Hit a c x (x+n) ↔ S a c n := by
      constructor
      · rintro ⟨j,g,v⟩; rwa [show n=j by omega]
      exact fun h => ⟨n,h,rfl⟩
    rw [propext eq]

theorem mass (lt : c<a) (e : init a c x) :
    pop (left a c x) 0 (x+a*a) + 1 = x := by
  have z : ∀ y, Hit a c x y → init a c y := by
    rintro y ⟨d,w,rfl⟩
    exact ⟨Nat.add_pos_left e.1 d,add e.2 w⟩
  have p := pieces (P:=init a c) (Q:=left a c x) (R:=Hit a c x)
    (by intro y; exact ⟨fun h => (Classical.em (Hit a c x y)).elim Or.inr (fun u => .inl ⟨h,u⟩),
      fun v => v.elim And.left (z y)⟩)
    (fun _ h => h.2) (x+a*a)
  rw [zeros] at p
  have both := popDrop (P:=S a c) (Q:=init a c) (x:=0) (l:=0) (r:=x+a*a)
    (by omega) (by have := e.1; omega) S.empty
    (by intro y _ _; change (0<y ∧ S a c y) ↔ _; exact
       ⟨fun v => ⟨v.2,Nat.ne_of_gt v.1⟩,fun v => ⟨Nat.pos_of_ne_zero v.2,v.1⟩⟩)
  have endsum : ∀ t, pop (S a c) 0 (t+a*a) = pop (S a c) 0 (a*a) + t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show t+1+a*a=t+a*a+1 by omega,popEnd,ite_eq_left (above lt (by omega)),ih]
      omega
  rw [endsum] at both
  omega

theorem odd (lt : c<a) (e : init a c x) (q : Fixed a c (left a c x) f) :
    x%2=1 := by
  have v := q.toMatching.parity (l:=0) (r:=x+a*a) (by
    intro z h
    exact ⟨Nat.zero_le _,Nat.lt_of_not_ge (fun b => h.2 ⟨z-x,above lt (by omega),by omega⟩)⟩)
  have t := mass lt e
  omega

theorem cutParity (lt : c<a) (q : Fixed a c (left a c x) f) (tpos : 0<t)
    (p : ∀ z, z<a → (S a c (t*a+z) ∧ ¬Hit a c x (t*a+z) ↔ z<l))
    (le : l≤a) : l%2=0 := by
  have g := stable lt (below x) q tpos
  have gt : 0<t*a := Nat.mul_pos tpos (by omega)
  have eq : slab (left a c x) a t = seg (t*a) (t*a+l) := by
    funext y; apply propext
    constructor
    · rintro ⟨⟨⟨_,e⟩,h⟩,u,v⟩
      have b := p (y-t*a) (by omega)
      rw [Nat.add_sub_cancel' u] at b
      have := b.mp ⟨e,h⟩
      exact ⟨u,by omega⟩
    · rintro ⟨u,v⟩
      have b := p (y-t*a) (by omega)
      rw [Nat.add_sub_cancel' u] at b
      have d := b.mpr (by omega)
      exact ⟨⟨⟨by omega,d.1⟩,d.2⟩,u,by omega⟩
  rw [eq] at g
  have := even g.toMatching
  omega

end Fixed
