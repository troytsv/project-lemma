module

public import Proof.Detour
public import Proof.Ports

@[expose] public section

namespace Thin.Plus
open Site

/-- A strip of nominal width 4r+3. In the last row we first use only
    columns below 4r+2. Exactly the rows of even column parity need
    another mark. Its new auxiliary at 3r+2 is outside the used range. -/
def NextRail (r a h : Nat) (A : Trace Site) :=
  ∀ s, (s=0 ∨ s=2*r+1) → (h+s)%2=a → Rail A r h (h-1) s

structure Tail (r a h : Nat) (A : Trace Site) : Prop where
  ready : NextRail r a h A
  bars : ∀ x, x+2≤2*r+(a+h)%2 → x%2=(a+h)%2 → Wide r A h (h-1) x

def Retain (r a h : Nat) (A B : Trace Site) :=
  ∀ ⦃i x l y⦄, A.Edge (mark i x) (aux l y) → (l≠h-1 ∨ (y≠r ∧ y≠3*r+1) ∨ (y≠r ∧ (a+(h+1))%2=1)) →
    B.Edge (mark i x) (aux l y)

structure Raw (r a w k : Nat) (A C : Trace Site) : Prop where
  inside : ∀ ⦃z⦄, C.Has z → Fits a 0 (4*r+3) (k+1) z
  legal : ∀ ⦃x y⦄, C.Edge x y → Near r x y
  marks : ∀ i x, C.Has (mark i x) ↔
    (i+x)%2=a ∧ ((i≤k ∧ x<w) ∨ (i=k+1 ∧ x<4*r+2))
  free : ¬ C.Has (aux k (3*r+2))
  keep : Retain r a k A C
  joint : (a+(k+1))%2=0 → C.Edge (mark k (2*r+1)) (aux k (3*r+1))
  tail : Tail r a (k+1) C
  large : 3≤C.n

variable {r a k w s t u v p h : Nat} {A B C : Trace Site}

theorem Tail.copy (F : Tail r a h A)
    (P : ∀ ⦃x y⦄, A.Edge (mark h x) (aux (h-1) y) → B.Edge (mark h x) (aux (h-1) y)) :
    Tail r a h B := by
  constructor
  · intro x hx par
    obtain ⟨i,j,e⟩ := F.ready x hx par
    exact ⟨P i,P j,e⟩
  intro x hx par
  obtain ⟨i,j,e⟩ := F.bars x hx par
  exact ⟨P i,P j,e⟩

private theorem splice (hr : 3≤r) (F : Strip r a 0 w k A)
    (L : Circle r 0 k p B) (X : Cross r p s t u v) (old : Rail A r k (k-1) s) :
    ∃ C, Crossing r 0 k s t u v A B C := by
  have dis : A.Apart B := by
    intro x i j
    have e := F.inside i
    have f := L.inside j
    cases x <;> simp only [Fits,InLevel] at e f <;> omega
  unfold Cross at X
  have new := L.links t (by omega) (by omega)
  have pos (j : Nat) (hj : j = u ∨ j = v) :
      (A.Has (aux k j) → aux k j = aux (k-1) (s+r)) ∧
      (B.Has (aux k j) → aux k j = aux k (t+r)) := by
    constructor
    · intro y
      have e := F.inside y
      simp only [Fits] at e
      omega
    intro y
    have e := L.inside y
    simp only [InLevel] at e
    exact congrArg (aux k) (by omega)
  simp only [Crossing,Nat.zero_add]
  simp only [Nat.zero_add] at new
  exact Trace.weave dis old new
    (by rintro _ (rfl|rfl); exact pos u (.inl rfl); exact pos v (.inr rfl))
    (by intro e; have := (aux.inj e).2; omega)

theorem raw (hr : 3≤r) (ha : a<2) (hw : w≤4*r+3) (hk : 0<k)
    (F : Strip r a 0 w k A) (N : NextRail r a k A) :
    ∃ C, Raw r a w k A C := by
  let p := (a+(k+1))%2
  have hp : p=(a+(k+1))%2 := rfl
  obtain ⟨s,t,u,v,X⟩ := cross_exists r (show p<2 by omega)
  have opts : s=0 ∨ s=2*r+1 := by unfold Cross at X; omega
  have L := make_circle hr (p:=p) (by omega) 0 k
  obtain ⟨C,D⟩ := splice hr F L X (N s opts (by unfold Cross at X; omega))
  simp only [Crossing,Nat.zero_add] at D
  unfold Cross at X
  refine ⟨C,?_⟩
  constructor
  · intro z t
    rcases (D.mem _).1 t with (⟨i,_⟩|rfl)|(⟨i,_⟩|rfl)
    · have q := F.inside i
      cases z <;> simp only [Fits] at q ⊢ <;> omega
    · simp only [Fits]; omega
    · have q := L.inside i
      cases z <;> simp only [Fits,InLevel] at q ⊢ <;> omega
    simp only [Fits]; omega
  · apply D.legal near_symm F.legal L.legal <;> simp [Near,Reach] <;> omega
  · intro i x
    rw [D.mem]
    constructor
    · rintro ((⟨j,_⟩|j)|(⟨j,_⟩|j))
      · have q := F.inside j
        simp only [Fits] at q
        omega
      · cases j
      · have q := L.inside j
        simp only [InLevel] at q
        omega
      cases j
    rintro ⟨e,⟨z,l⟩|⟨rfl,l⟩⟩
    · exact .inl (.inl ⟨F.covers _ _ z (Nat.zero_le _) l e,by intro j; cases j⟩)
    exact .inr (.inl ⟨L.covers _ (Nat.zero_le _) (by omega) (by omega),by intro j; cases j⟩)
  · intro m
    rcases (D.mem _).1 m with (⟨j,_⟩|j)|(⟨j,_⟩|j)
    · have q := F.inside j
      simp only [Fits] at q
      omega
    · have := (aux.inj j).2; omega
    · have q := L.inside j
      simp only [InLevel] at q
      omega
    have := (aux.inj j).2; omega
  · intro i x l y j away
    exact D.left j (by intro e; cases e) (by intro e; have := aux.inj e; omega)
  · intro h
    rw [← show s=2*r+1 by omega,← show u=3*r+1 by omega]
    exact (D.edges _ _).mpr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))
  · constructor
    · intro x hx par
      obtain ⟨i,j,e⟩ := L.links x (by omega) (by omega)
      simp only [Nat.zero_add] at i j e
      have q : aux k (x+r) ≠ aux k (t+r) := by intro z; have := (aux.inj z).2; omega
      exact ⟨D.right i (by intro m; cases m) q,D.right j (by intro m; cases m) q,e⟩
    intro x hx par
    obtain ⟨i,j,e⟩ := wide_link (p:=p) hr k x (by omega) (by omega)
    have q : aux k (x+r+1) ≠ aux k (t+r) := by intro z; have := (aux.inj z).2; omega
    exact ⟨D.right i (by intro m; cases m) q,D.right j (by intro m; cases m) q,e⟩
  rw [D.size,L.size]
  omega

end Thin.Plus
