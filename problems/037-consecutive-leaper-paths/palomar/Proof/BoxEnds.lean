module

public import Proof.OddBlock

@[expose] public section

namespace ThinWrap.Peel

-- The trim parameter d is either 0 or 1. Raising the minimum coordinate
-- sum by one removes precisely the two odd sites at the near corner.
def oBox (r c h d : Int) (p : V) : Prop :=
  r ≤ p.1 ∧ p.1 ≤ r+2*h ∧ c ≤ p.2 ∧ p.2 ≤ c+2*h-2 ∧
  (p.1+p.2)%2=1 ∧ r+c+1+d ≤ p.1+p.2

def nearO (r c h d : Int) (p : V) : Prop :=
  flat r (c+1+d) (c+2*h-2) p ∨ tall c (r+1+d) (r+2*h-2) p

theorem nearRun (r c h d : Int) (par : (r+c)%2=0) (hh : 2 ≤ h)
    (hd : d=0 ∨ d=1) :
    Rope (nearO r c h d) (r+1,c+2*h-2) (r+2*h-2,c+1) := by
  have top : Rope (flat r (c+1+d) (c+2*h-2)) (r+d,c+1+d) (r+1,c+2*h-2) := by
    apply flatRun <;> simp only [flat] <;> omega
  have side : Rope (tall c (r+1+d) (r+2*h-2)) (r+1+d,c+d) (r+2*h-2,c+1) := by
    apply tallRun <;> simp only [tall] <;> omega
  exact top.reverse.join side (by
    intro p hp hq
    simp only [flat,tall] at hp hq
    omega) ⟨Or.inl (by omega),Or.inr (by omega)⟩

-- k=2 starts at the ordinary corner. At h=2 the near arc has already
-- used that site, so the far arc starts one step later, with k=3.
def farO (r c h k : Int) (p : V) : Prop :=
  tall (c+2*h-3) (r+k) (r+2*h-1) p ∨ flat (r+2*h-1) c (c+2*h-3) p

theorem farRun (r c h k : Int) (par : (r+c)%2=0) (hh : 2 ≤ h)
    (hk : k=2 ∨ k=3) :
    Rope (farO r c h k) (r+k,c+2*h+k-5) (r+2*h-1,c) := by
  have side : Rope (tall (c+2*h-3) (r+k) (r+2*h-1))
      (r+k,c+2*h+k-5) (r+2*h-1,c+2*h-2) := by
    apply tallRun <;> simp only [tall] <;> omega
  have base : Rope (flat (r+2*h-1) c (c+2*h-3))
      (r+2*h-1,c) (r+2*h,c+2*h-3) := by
    apply flatRun <;> simp only [flat] <;> omega
  exact side.join base.reverse (by
    intro p hp hq
    simp only [flat,tall] at hp hq
    omega) ⟨Or.inl (by omega),Or.inr (by omega)⟩

theorem oAt (r c h d : Int) (par : (r+c)%2=0) (hh : 1 ≤ h)
    (hd : d=0 ∨ d=1) (small : h=1 → d=0) :
    Rope (oBox r c h d) (r+1,c+2*h-2) (r+2*h-1,c) := by
  by_cases one : h=1
  · have zero := small one
    refine (point (r+1,c)).same ?_ ?_ ?_
    · intro p
      constructor
      · intro eq
        change p = (r+1,c) at eq
        subst p
        simp only [oBox]
        omega
      · intro hp
        simp only [oBox] at hp
        apply Prod.ext <;> omega
    · apply Prod.ext <;> omega
    · apply Prod.ext <;> omega
  have firstArc := nearRun r c h d par (by omega) hd
  by_cases two : h=2
  · have secondArc := farRun r c h 3 par (by omega) (Or.inr rfl)
    have both := firstArc.join secondArc (by
      intro p hp hq
      simp only [nearO,farO,flat,tall] at hp hq
      omega) ⟨Or.inl (by omega),Or.inl (by omega)⟩
    refine both.same ?_ rfl rfl
    intro p
    simp only [nearO,farO,flat,tall,oBox]
    omega
  have middle := (oAt (r+2) (c+2) (h-2) 0 (by omega) (by omega)
    (Or.inl rfl) (fun _ => rfl)).reverse
  have inside := firstArc.join middle (by
    intro p hp hq
    simp only [nearO,flat,tall,oBox] at hp hq
    omega) ⟨Or.inr (by omega),Or.inl (by omega)⟩
  have secondArc := farRun r c h 2 par (by omega) (Or.inl rfl)
  have allArcs := inside.join secondArc (by
    intro p hp hq
    simp only [nearO,farO,flat,tall,oBox] at hp hq
    omega) ⟨Or.inr (by omega),Or.inl (by omega)⟩
  refine allArcs.same ?_ rfl rfl
  intro p
  simp only [nearO,farO,flat,tall,oBox]
  omega
termination_by h.toNat
decreasing_by omega

theorem oFull (h : Int) (hh : 1 ≤ h) :
    Rope (cell (2*h-1)) (1,2*h-2) (2*h-1,0) := by
  refine (oAt 0 0 h 0 (by omega) hh (Or.inl rfl) (fun _ => rfl)).same ?_ ?_ ?_
  · intro p
    simp only [oBox,cell]
    omega
  · apply Prod.ext <;> omega
  · apply Prod.ext <;> omega

theorem oTrim (h : Int) (hh : 2 ≤ h) :
    Rope (fun p => cell (2*h-1) p ∧ p≠(0,1) ∧ p≠(1,0)) (1,2*h-2) (2*h-1,0) := by
  refine (oAt 0 0 h 1 (by omega) (by omega) (Or.inr rfl) (by omega)).same ?_ ?_ ?_
  · rintro ⟨i,j⟩
    simp only [oBox,cell,Ne,Prod.mk.injEq]
    omega
  · apply Prod.ext <;> omega
  · apply Prod.ext <;> omega

def sBox (r c h : Int) (p : V) : Prop :=
  r ≤ p.1 ∧ p.1 ≤ r+2*h ∧ c ≤ p.2 ∧ p.2 ≤ c+2*h ∧ (p.1+p.2)%2=1

def farS (r c h : Int) (p : V) : Prop :=
  tall (c+2*h-1) (r+1) (r+2*h-1) p ∨ flat (r+2*h-1) c (c+2*h-1) p

theorem bottomRun (r c h : Int) (par : (r+c)%2=0) (hh : 1 ≤ h) :
    Rope (farS r c h) (r+1,c+2*h) (r+2*h-1,c) := by
  have side : Rope (tall (c+2*h-1) (r+1) (r+2*h-1))
      (r+1,c+2*h) (r+2*h-1,c+2*h) := by
    apply tallRun <;> simp only [tall] <;> omega
  have base : Rope (flat (r+2*h-1) c (c+2*h-1))
      (r+2*h-1,c) (r+2*h,c+2*h-1) := by
    apply flatRun <;> simp only [flat] <;> omega
  exact side.join base.reverse (by
    intro p hp hq
    simp only [flat,tall] at hp hq
    omega) ⟨Or.inl (by omega),Or.inr (by omega)⟩

theorem sAt (r c h : Int) (par : (r+c)%2=0) (hh : 1 ≤ h) :
    Rope (sBox r c h) (r,c+1) (r+2*h-1,c) := by
  have firstArc : Rope (tall c r (r+2*h-2)) (r,c+1) (r+2*h-2,c+1) := by
    apply tallRun <;> simp only [tall] <;> omega
  have far := bottomRun r c h par hh
  by_cases one : h=1
  · have both := firstArc.join far (by
      intro p hp hq
      simp only [farS,flat,tall] at hp hq
      omega) ⟨Or.inl (by omega),Or.inl (by omega)⟩
    refine both.same ?_ rfl rfl
    intro p
    simp only [farS,flat,tall,sBox]
    omega
  have top : Rope (flat r (c+2) (c+2*h-1)) (r+1,c+2) (r,c+2*h-1) := by
    apply flatRun <;> simp only [flat] <;> omega
  have secondArc := top.join far (by
    intro p hp hq
    simp only [farS,flat,tall] at hp hq
    omega) ⟨Or.inl rfl,Or.inl (by omega)⟩
  by_cases two : h=2
  · have both := firstArc.join secondArc (by
      intro p hp hq
      simp only [farS,flat,tall] at hp hq
      omega) ⟨Or.inr (by omega),Or.inl (by omega)⟩
    refine both.same ?_ rfl rfl
    intro p
    simp only [farS,flat,tall,sBox]
    omega
  have middle := (sAt (r+2) (c+2) (h-2) (by omega) (by omega)).reverse
  have inside := firstArc.join middle (by
    intro p hp hq
    simp only [tall,sBox] at hp hq
    omega) ⟨Or.inr (by omega),Or.inl (by omega)⟩
  have allArcs := inside.join secondArc (by
    intro p hp hq
    simp only [farS,flat,tall,sBox] at hp hq
    omega) ⟨Or.inr (by omega),Or.inr (by omega)⟩
  refine allArcs.same ?_ rfl rfl
  intro p
  simp only [farS,flat,tall,sBox]
  omega
termination_by h.toNat
decreasing_by omega

theorem sFull (h : Int) (hh : 1 ≤ h) :
    Rope (fun p => 0 ≤ p.1 ∧ p.1 < 2*h+1 ∧ 0 ≤ p.2 ∧ p.2 < 2*h+1 ∧ (p.1+p.2)%2=1)
      (0,1) (2*h-1,0) := by
  refine (sAt 0 0 h (by omega) hh).same ?_ ?_ ?_
  · intro p
    simp only [sBox]
    omega
  · apply Prod.ext <;> omega
  · apply Prod.ext <;> omega

end ThinWrap.Peel
