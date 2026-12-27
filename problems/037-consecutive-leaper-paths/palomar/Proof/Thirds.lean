module

public import Proof.Short

@[expose] public section
namespace Thin.Wide.Short

variable {r l a : Int} {sw : Bool} {P : Int → Prop}

theorem head (d : Data r l a) (e : Along (Wire r l a sw) P) (b : Balanced r P)
    (i : Int) (lo : 0≤i) (hi : i<a) :
    (E P i ↔ E P 0) ∧ (O P i ↔ O P 0) := by
  have ar := d.positive.2
  have f (j : Int) (u : 0≤j) (v : j<i) :
      (E P (j+1) ↔ E P j) ∧ (O P (j+1) ↔ O P j) := by
    have pair := b.shift (j+1) (by omega) (by omega)
    rw [show j+1-1=j by omega] at pair
    exact ⟨(e (.rail0 (j+1) (by omega) (by omega))).trans pair.1,
      (e (.rail1 (j+1) (by omega) (by omega))).trans pair.2⟩
  exact ⟨(interval lo (fun j u v => (f j u v).1.symm)).symm,
    (interval lo (fun j u v => (f j u v).2.symm)).symm⟩

theorem tilt (d : Data r l a) (e : Along (Wire r l a sw) P) (b : Balanced r P)
    (i : Int) (lo : a≤i) (hi : i<r) :
    (O P i ↔ E P (i-1)) ∧ (E P (i+1) ↔ O P (i-1)) := by
  have ap := d.positive.1
  have jump := b.shift i (by omega) (by omega)
  have h := (e (.tilt1 i lo hi)).trans jump.2
  rw [show 2*i+2=2*(i+1) by omega] at h
  exact ⟨(e (.tilt0 i lo hi)).trans jump.1,h⟩

/-- Two successive sloping links identify even columns three indices apart. -/
theorem back (d : Data r l a) (e : Along (Wire r l a sw) P) (b : Balanced r P)
    (i : Int) (lo : a-1≤i) (hi : i≤r) :
    E P i ↔ E P (a-1+(i-a+1)%3) := by
  suffices ∀ k : Nat, i<a+2+k → (E P i ↔ E P (a-1+(i-a+1)%3)) by
    exact this (i-a+1).toNat (by omega)
  intro k
  induction k generalizing i with
  | zero =>
    intro z
    rw [show a-1+(i-a+1)%3=i by omega]
  | succ k ih =>
    intro z
    by_cases h : i<a+2
    · rw [show a-1+(i-a+1)%3=i by omega]
    have u := (tilt d e b (i-1) (by omega) (by omega)).2
    have v := (tilt d e b (i-2) (by omega) (by omega)).1
    rw [show i-1+1=i by omega,show i-1-1=i-2 by omega] at u
    rw [show i-2-1=i-3 by omega] at v
    have j := ih (i-3) (by omega) (by omega) (by omega)
    rw [show (i-3-a+1)%3=(i-a+1)%3 by omega] at j
    exact u.trans (v.trans j)

/-- Only the first pair of arms needs this choice. Leaving that pair
    parallel on the wrong residue can produce two closed components. -/
def change (r a : Int) : Bool := decide ((r-a)%3≠2)

theorem anchors (d : Data r l a) (e : Along (Wire r l a (change r a)) P) (b : Balanced r P) :
    (E P 0 ↔ O P 0) ∧ (E P r ↔ E P 0) ∧ (O P r ↔ E P 0) := by
  have ⟨ap,ar⟩ := d.positive
  have eq : (P (2*r+2) ↔ E P r) ∧ (P (2*r+3) ↔ O P r) := b.first
  have lh := d.left
  by_cases no : l=0
  · have u : E P 0 ↔ E P r := e (.base0 no)
    have v : O P 0 ↔ O P r := e (.base1 no)
    have f := eq.1.symm.trans ((e (.right (.inl no))).trans eq.2)
    exact ⟨u.trans (f.trans v.symm),u.symm,f.symm.trans u.symm⟩
  have alt := (chain (by omega)).turn e
  have end' := back d e b r (by omega) (by omega)
  have head' := head d e b (a-1) (by omega) (by omega)
  by_cases q : (r-a)%3=2
  · have s : change r a=false := by simp [change,q]
    have u : E P 0 ↔ O P 0 := e (.left (by omega) s)
    have f := eq.1.symm.trans ((e (.right (.inr s))).trans eq.2)
    rw [show a-1+(r-a+1)%3=a-1 by omega] at end'
    exact ⟨u,end'.trans head'.1,f.symm.trans (end'.trans head'.1)⟩
  have s : change r a=true := by simp [change,q]
  have u : E P 0 ↔ E P r := (e (.cross0 (by omega) s)).trans eq.1
  have v : O P 0 ↔ O P r := (e (.cross1 (by omega) s)).trans eq.2
  have f : E P r ↔ O P r := by
    by_cases z : (r-a)%3=0
    · rw [show a-1+(r-a+1)%3=a by omega] at end'
      exact end'.trans alt
    rw [show a-1+(r-a+1)%3=a+1 by omega] at end'
    exact end'.trans ((tilt d e b a (by omega) (by omega)).2.trans (head'.2.trans v))
  exact ⟨u.trans (f.trans v.symm),u.symm,f.symm.trans u.symm⟩

theorem together (d : Data r l a) (e : Along (Wire r l a (change r a)) P) (b : Balanced r P)
    (i : Int) (lo : 0≤i) (hi : i≤r) : (E P i ↔ P 0) ∧ (O P i ↔ P 0) := by
  have ⟨ap,ar⟩ := d.positive
  obtain ⟨u,v,w⟩ := anchors d e b
  have even (j : Int) (h : 0≤j) (k : j≤r) : E P j ↔ E P 0 := by
    by_cases head0 : j<a
    · exact (head d e b j h head0).1
    have f := back d e b j (by omega) k
    let z := a-1+(j-a+1)%3
    have zdef : z=a-1+(j-a+1)%3 := rfl
    have given := head d e b (a-1) (by omega) (by omega)
    apply f.trans
    rcases (show z=a-1 ∨ z=a ∨ z=a+1 by omega) with eq|eq|eq <;> rw [←zdef,eq]
    · exact given.1
    · by_cases last : a=r
      · exact last.symm ▸ v
      have x := d.start
      exact ((chain (by omega)).turn e).trans w
    exact (tilt d e b a (by omega) (by omega)).2.trans (given.2.trans u.symm)
  refine ⟨even i lo hi,?_⟩
  by_cases fin : i=r
  · subst i; exact w
  by_cases first : i<a
  · exact (head d e b i lo first).2.trans u.symm
  exact (tilt d e b i (by omega) (by omega)).1.trans (even (i-1) (by omega) (by omega))

theorem hub (d : Data r l a) : Hub r l 0 (Wire r l a (change r a)) := by
  have hl := d.left
  refine ⟨(slots d).toSound,cover d,?_,?_,?_⟩
  · intro x active c
    unfold inside at active
    unfold core at c
    exact (chain (by omega)).joint (slots d) x (by omega) (by omega)
  · by_cases h : l=0
    · rw [h,Int.neg_zero,Int.sub_zero]
      exact pin.first (.base0 rfl)
    exact pin.last (.enter (by omega))
  intro P e b x hx
  by_cases h : core r x
  · exact b.recover d.step (together d e b) _ h
  unfold inside at hx
  unfold core at h
  have w := (chain (by omega)).cover e x (by omega) (by omega)
  exact w.trans (anchors d e b).2.2

end Thin.Wide.Short
