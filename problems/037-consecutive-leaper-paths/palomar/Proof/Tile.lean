module

public import Proof.Layers

@[expose] public section

namespace Thin
open Site

/-- The link at level k is consumed by the next level. The two ports
    and the level-zero closing link are protected throughout. -/
structure Stair (r a b k : Nat) (A : Trace Site) : Prop where
  size : A.n = (k+1)*(4*r+2)
  strip : Strip r a b (b+(4*r+2)) k A
  seam : Seams r a b (b+(4*r+2)) A
  rail : ∀ s, (s = 0 ∨ s = 2*r+1) → (k+s)%2 = a → Rail A r k (k-1) (b+s)
  upper : a=0 → Rail A r 0 0 b
  lower : k=r → a=1 → Rail A r r (r-1) (b+(r+1))

variable {r a b k s t u v : Nat} {A B : Trace Site}

theorem stair_one (hr : 3 ≤ r) (ha : a < 2) (hb : b%2=0) :
    ∃ A, Stair r a b 1 A := by
  obtain ⟨A,M⟩ := join_roofs hr ha hb
  refine ⟨A,⟨M.size,M.strip,M.seam,?_,?_,?_⟩⟩
  · intro s h p
    rcases h with rfl | rfl
    · have m := M.left
      rw [show a=1 by omega] at m
      exact m
    have m := M.right
    rw [show 1-a=1 by omega] at m
    unfold Rail
    rw [show b+(2*r+1)=b+2*r+1 by omega,show b+2*r+1+r=b+3*r+1 by omega,
      show b+2*r+1+2*r=b+4*r+1 by omega]
    exact m
  · intro e
    have h := M.left
    rw [e] at h
    exact h
  intro e
  omega

theorem stair_step (hr : 3 ≤ r) (ha : a < 2) (hb : b%2=0) (hk : 1 ≤ k)
    (M : Stair r a b k A) : ∃ C, Stair r a b (k+1) C := by
  obtain ⟨s,t,u,v,X⟩ := cross_exists r (Nat.mod_lt (a+(k+1)) (show 0<2 by decide))
  have x := X
  unfold Cross at x
  obtain ⟨C,G⟩ := grow hr ha hb M.strip X (M.rail s (by omega) (by omega))
  refine ⟨C,⟨?_,G.strip,?_,?_,?_,?_⟩⟩
  · rw [G.size,M.size,Nat.succ_mul (k+1)]
  · exact ⟨G.retain M.seam.startPort (by omega),G.retain M.seam.endPort (by omega)⟩
  · intro i h p
    exact G.fresh i (by omega) (by omega) (by omega)
  · intro z
    have h := M.upper z
    have keep : 0 ≠ k-1 ∨ b+r ≠ b+s+r := by omega
    exact ⟨G.retain h.1 keep,G.retain h.2.1 keep,h.2.2⟩
  intro e one
  have q := G.fresh (r+1) (by omega) (by omega) (by omega)
  rw [e,show k=r-1 by omega] at q
  exact q

/-- One tile with a fixed attachment pair for each family. -/
theorem tile (hr : 3 ≤ r) (ha : a < 2) (hb : b%2=0) : ∃ A, Stair r a b r A := by
  suffices ∀ k : Nat, 1 ≤ k → ∃ A, Stair r a b k A from this r (by omega)
  intro k
  induction k with
  | zero => intro e; omega
  | succ k ih =>
    intro _
    by_cases z : k=0
    · subst k
      exact stair_one hr ha hb
    obtain ⟨A,M⟩ := ih (by omega)
    exact stair_step hr ha hb (by omega) M

/-- After any positive number of tiles the closing links of the first
    tile and the two outside ports are still available. -/
structure Run (r a n : Nat) (A : Trace Site) : Prop where
  size : A.n = (r+1)*n
  strip : Strip r a 0 n r A
  seam : Seams r a 0 n A
  upper : a=0 → Rail A r 0 0 0
  lower : a=1 → Rail A r r (r-1) (r+1)

theorem otherLayer {i j k x y u v : Nat} (h : k ≠ 0 ∨ u ≠ v) :
    ¬ Ends (mark i x) (aux 0 u) (mark j y) (aux k v) := by
  rintro (⟨_,e⟩ | ⟨e,_⟩)
  · exact h.elim (fun ne => ne (aux.inj e).1) (fun ne => ne (aux.inj e).2.symm)
  cases e

theorem repeat_step (hr : 3 ≤ r) (ha : a < 2) (hb : b%2=0) (wide : 4*r+2 ≤ b)
    (M : Run r a b A) : ∃ C, Run r a (b+(4*r+2)) C := by
  obtain ⟨B,N⟩ := tile hr ha hb
  have la : 3 ≤ A.n := by
    rw [M.size,Nat.succ_mul]
    omega
  have lb : 3 ≤ B.n := by
    rw [N.size,Nat.succ_mul]
    omega
  obtain ⟨C,S⟩ := Trace.switch la lb (M.strip.disjoint N.strip) M.seam.endPort N.seam.startPort
  have e : Near r (top a (b-(r+1))) (aux 0 b) := by
    simp only [top,Near,Reach]
    omega
  have f : Near r (aux 0 (b-1)) (top a (b+r)) := by
    simp only [top,Near,Reach]
    omega
  refine ⟨C,⟨?_,M.strip.merge N.strip (by omega) (by omega) S e f,?_,?_,?_⟩⟩
  · rw [S.size,M.size,N.size,Nat.mul_add (r+1) b]
  · exact ⟨S.left M.seam.startPort (otherAux (by omega)),
      S.right N.seam.endPort (otherAux (by omega))⟩
  · intro h
    obtain ⟨p,q,z⟩ := M.upper h
    exact ⟨S.left p (otherAux (by omega)), S.left q (otherAux (by omega)), z⟩
  intro h
  obtain ⟨p,q,z⟩ := M.lower h
  exact ⟨S.left p (otherLayer (by omega)), S.left q (otherLayer (by omega)), z⟩

theorem run (hr : 3 ≤ r) (ha : a < 2) (q : Nat) (hq : 0 < q) : ∃ A, Run r a ((4*r+2)*q) A := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [Nat.mul_succ]
    by_cases z : q = 0
    · subst q
      rw [Nat.mul_zero,Nat.zero_add]
      obtain ⟨A,M⟩ := tile hr ha (b:=0) rfl
      refine ⟨A,⟨M.size,?_,?_,M.upper,?_⟩⟩
      · simpa only [Nat.zero_add] using M.strip
      · simpa only [Nat.zero_add] using M.seam
      simpa only [Nat.zero_add] using M.lower rfl
    obtain ⟨A,M⟩ := ih (by omega)
    have even : (4*r+2)*q%2=0 := by
      rw [Nat.mul_mod, show (4*r+2)%2=0 by omega]
      simp
    have wide : 4*r+2 ≤ (4*r+2)*q := by
      have t := Nat.mul_le_mul_left (4*r+2) (show 1≤q by omega)
      rw [Nat.mul_one] at t
      exact t
    exact repeat_step hr ha even wide M

end Thin
