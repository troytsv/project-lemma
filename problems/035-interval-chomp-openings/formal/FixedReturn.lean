import Forced

namespace Fixed
open JournalSix Interval

def swap (x : Nat) := if x%2=0 then x+1 else x-1

variable {P : Board} {a c x y d : Nat} {f : Nat → Nat}

theorem twice (x : Nat) : swap (swap x)=x := by
  unfold swap; split <;> split <;> omega

theorem neighbours (hc : 0<c) (lt : c<a) (ha : a%2=0) (h : c=1 ∨ c%2=0)
    (u : S a c d) (odd : d%2=1) : S a c (d-1) ∧ S a c (d+1) := by
  rcases h with h|h
  · have r : Region a c := ⟨hc,lt,by omega⟩
    rw [member r,member r]
    rw [member r] at u
    omega
  induction u with
  | empty => omega
  | @append n g e lo hi ih =>
    by_cases q : g%2=1
    · have v := S.append e (g:=g-1) (by omega) (by omega)
      exact ⟨by rwa [show n+g-1=n+(g-1) by omega],
        S.append e (g:=g+1) (by omega) (by omega)⟩
    obtain ⟨b,t⟩ := ih (by omega)
    rw [show n+g-1=n-1+g by omega,show n+g+1=n+1+g by omega]
    exact ⟨S.append b lo hi,S.append t lo hi⟩

theorem flip (hc : 0<c) (lt : c<a) (ha : a%2=0) (h : c=1 ∨ c%2=0)
    (b : Hit a c x y) : Erased a c x (swap x) (swap y) := by
  obtain ⟨d,g,rfl⟩ := b
  by_cases t : d%2=1
  · obtain ⟨u,v⟩ := neighbours hc lt ha h g t
    left
    unfold swap; split
    · exact ⟨d+1,v,by omega⟩
    · exact ⟨d-1,u,by omega⟩
  right
  exact ⟨d,g,by unfold swap; split <;> split <;> omega⟩

theorem paired (hc : 0<c) (lt : c<a) (ha : a%2=0) (h : c=1 ∨ c%2=0) :
    Fixed a c allPts swap := by
  refine ⟨⟨fun _ _ => trivial,fun x _ => twice x,?_⟩,?_,?_⟩
  · intro x _
    unfold swap; split <;> omega
  · intro x _ b
    have e := firstHit b
    unfold swap at e; split at e <;> omega
  · intro x y _ _ t
    rcases t with b|b
    · exact flip hc lt ha h b
    have u := flip hc lt ha h b
    rw [twice] at u
    exact Or.symm u

theorem ray (hc : 0<c) (lt : c<a) :
    available a c allPts ↔ a%2=0 ∧ (c=1 ∨ c%2=0) :=
  ⟨rayNecessary hc lt,fun h => ⟨swap,paired hc lt h.1 h.2⟩⟩

theorem original (hc : 0<c) (lt : c<a) :
    available a c (init a c) ↔ a%2=0 ∧ c=1 := by
  refine ⟨originalNecessary hc lt,?_⟩
  rintro ⟨h,t⟩
  have r : Region a c := ⟨hc,lt,by omega⟩
  refine ⟨swap,(paired hc lt h (.inl t)).restrict (fun _ _ => trivial) ?_⟩
  rintro x ⟨q,b⟩
  rw [member r] at b
  change 0<swap x ∧ S a c (swap x)
  rw [member r]; unfold swap; split <;> omega

theorem many (lt : c<a) (v : Nat) : ∀ n, n≤v → S a c (v*a+n) := by
  induction v with
  | zero =>
    intro n h
    rw [show 0*a+n=0 by simp; omega]
    exact .empty
  | succ v ih =>
    intro n hn
    cases n with
    | zero =>
      have t := S.append (ih 0 (by omega)) (g:=a) (by omega) (by omega)
      rw [Nat.succ_mul]
      simpa using t
    | succ n =>
      have t := S.append (ih n (by omega)) (g:=a+1) (by omega) (by omega)
      rwa [Nat.succ_mul,show v*a+a+n.succ=v*a+n+(a+1) by omega]

theorem above (lt : c<a) (t : a*a≤d) : S a c d := by
  have l : a ≤ d/a := (Nat.le_div_iff_mul_le (by omega)).mpr t
  have b : d%a < a := Nat.mod_lt _ (by omega)
  have e := many lt _ _ (Nat.le_of_lt (Nat.lt_of_lt_of_le b l))
  rwa [Nat.mul_comm,Nat.div_add_mod] at e

theorem same (lt : c<a) (P : Board) (x : Nat) :
    Physical.take a c P x = remaining a c P x := by
  funext y; apply propext
  unfold Physical.take remaining
  apply and_congr_right
  intro _
  rw [← Physical.monoid lt]
  constructor
  · rintro b ⟨d,g,rfl⟩
    rcases b with e|e
    · omega
    exact e (by simpa using g)
  · intro h
    by_cases e : y<x
    · left; exact e
    right; exact fun t => h ⟨_,t,by omega⟩

theorem finiteLoss (lt : c<a) (q : Fixed a c P f) (n : Nat) (h : ∀ x, P x → x<n) :
    Physical.Lost a c P := by
  induction he : count P n using Nat.strongRecOn generalizing P with
  | ind k ih =>
    apply Physical.Lost.play (fun x _ => f x)
    · intro x u
      rw [same lt]
      exact ⟨q.mate x u,q.legal x u⟩
    intro x u
    rw [same lt,same lt]
    let R := remaining a c (remaining a c P x) (f x)
    have sub : ∀ z, R z → P z := fun _ e => e.1.1
    have drop : ¬R x := fun t => t.1.2 ⟨0,.empty,rfl⟩
    have step := size_down sub u drop n (h x u)
    rw [he] at step
    exact ih _ step (q.after u) (fun z v => h _ (sub z v)) rfl

theorem works (lt : c<a) (q : available a c P) : Physical.Lost a c P := by
  obtain ⟨f,q⟩ := q
  apply Physical.Lost.play (fun x _ => f x)
  · intro x u
    rw [same lt]
    exact ⟨q.mate x u,q.legal x u⟩
  intro x u
  rw [same lt,same lt]
  apply finiteLoss lt (q.after u) (x+a*a)
  rintro z ⟨⟨_,g⟩,_⟩
  exact Nat.lt_of_not_ge (fun t => g ⟨z-x,above lt (by omega),by omega⟩)

end Fixed
