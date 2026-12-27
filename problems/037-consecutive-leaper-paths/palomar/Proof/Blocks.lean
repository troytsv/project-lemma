module

public import Proof.Weave
public import Proof.OddBlock

@[expose] public section

namespace Thin.Fold

open ThinWrap ThinWrap.Peel

def sparks (k : Int) : Int := if k%2=0 then if k≤4 then 1 else 2 else 0

def blank (_ : Int) : Int := 0

private theorem rightTip (t : Int) (e : Int → Int) (i j : Int) :
    tips t e blank (i,j) = if j=t-1 then e i else 0 := by
  simp [tips,blank]

private theorem leftTip (t : Int) (e : Int → Int) (i j : Int) :
    tips t blank e (i,j) = if j=0 then e i else 0 := by
  simp [tips,blank]

-- Read the old patch at u x. The inverse v takes each old neighbour to a
-- new one, and pulls an edge-invariant predicate back to the old patch.
private theorem reindex {A : Dot → Prop} {w : Dot → Int} (h : Patch A w)
    (u v : Dot → Dot) (uv : ∀ x, u (v x)=x) (vu : ∀ x, v (u x)=x)
    (step : ∀ x y, diag (u x) (u y) → diag x y) :
    Patch (fun x => A (u x)) (fun x => w (u x)) := by
  obtain ⟨E,s,d,l,c⟩ := h
  refine ⟨fun x y => E (u x) (u y),fun _ _ a => s a,?_,?_,?_⟩
  · intro x y a
    obtain ⟨hx,hy,e⟩ := d a
    exact ⟨hx,hy,step x y e⟩
  · intro x hx
    refine (l (u x) hx).map v ?_ ?_ ?_
    · intro y hy
      change E (u x) (u (v y))
      rwa [uv]
    · intro y z _ _ e
      simpa only [uv] using congrArg u e
    · intro y hy
      exact ⟨u y,hy,vu y⟩
  intro P stable tip x hx
  have old : ∀ z, A z → P (v z) := by
    apply c (fun z => P (v z))
    · intro y z e
      apply stable
      change E (u (v y)) (u (v z))
      rwa [uv,uv]
    · intro z hz pos
      apply tip
      · change A (u (v z))
        rwa [uv]
      change 0 < w (u (v z))
      rwa [uv]
  simpa only [vu] using old (u x) hx

private theorem slide {A : Dot → Prop} {w : Dot → Int} (h : Patch A w) (c : Int) :
    Patch (fun x => A (x.1,x.2+c)) (fun x => w (x.1,x.2+c)) := by
  refine reindex h (fun x => (x.1,x.2+c)) (fun y => (y.1,y.2-c)) ?_ ?_ ?_
  · intro x
    apply Prod.ext <;> omega
  · intro x
    apply Prod.ext <;> omega
  intro x y e
  simp only [diag] at e ⊢
  omega

-- Every remaining site is a singleton, consuming both of its tips.
private theorem fill {A B : Dot → Prop} {f g : Dot → Int} (h : Patch A f)
    (sub : ∀ x, A x → B x)
    (old : ∀ x, A x → f x = g x)
    (extra : ∀ x, B x → ¬ A x → g x = 2) : Patch B g := by
  classical
  refine (h.join (Patch.singles (fun x => B x ∧ ¬ A x)) (fun _ a b => b.2 a)).same ?_ ?_
  · intro x
    constructor
    · exact fun e => e.elim (sub x) (fun b => b.1)
    intro b
    by_cases a : A x
    · exact .inl a
    exact .inr ⟨b,a⟩
  rintro x (a|⟨b,n⟩)
  · rw [ite_eq_left a]
    exact old x a
  rw [ite_eq_right n]
  exact (extra x b n).symm

private theorem capCount (a b c i j : Int) (ne : a≠b) :
    bit ((i,j)=(a,c)) + bit ((i,j)=(b,c)) =
      if j=c then bit (i=a ∨ i=b) else 0 := by
  simp only [bit,Prod.mk.injEq]
  by_cases col : j=c
  · subst j
    by_cases row : i=a
    · subst i
      simp [ne]
    simp [row]
  simp [col]

-- Use box 2 so that its rows already start at two. Restoring the columns
-- takes one slide. At t=2 both extensions meet the same singleton core.
theorem blockEven (t : Int) (ht : 2≤t) (even : t%2=0) :
    Patch (region 2 (t+3) t 1) (tips t sparks blank) := by
  have core := peel 2 (t-1) (by omega) (by omega)
  have first := (point (2,t+1)).join core (by
    intro p hp hq
    change p=(2,t+1) at hp
    subst p
    simp only [box] at hq
    omega) ⟨.inl rfl,.inr (by dsimp;omega)⟩
  have full := first.join (point (4,t+1)) (by
    intro p hp hq
    change p=(4,t+1) at hq
    subst p
    simp only [box,Prod.mk.injEq] at hp
    omega) (by
    simp only [diag,endRow]
    split <;> omega)
  refine fill (slide (Patch.rope full) 2) ?_ ?_ ?_
  · rintro ⟨i,j⟩ hp
    simp only [box,Prod.mk.injEq,region] at hp ⊢
    omega
  · rintro ⟨i,j⟩ hp
    simp only [box,Prod.mk.injEq] at hp
    rw [rightTip,capCount 2 4 (t+1) i (j+2) (by decide)]
    by_cases h : j=t-1
    · have ends : i=2 ∨ i=4 := by omega
      rw [ite_eq_left (show j+2=t+1 by omega),ite_eq_left h,
        bit,ite_eq_left ends,sparks,ite_eq_left (by omega),ite_eq_left (by omega)]
    rw [ite_eq_right (show j+2≠t+1 by omega),ite_eq_right h]
  · rintro ⟨i,j⟩ h n
    simp only [box,Prod.mk.injEq,region] at h n
    rw [rightTip,ite_eq_left (show j=t-1 by omega),sparks,
      ite_eq_left (by omega),ite_eq_right (by omega)]

theorem blockMirror (t : Int) (ht : 2≤t) (even : t%2=0) :
    Patch (region 2 (t+3) t 0) (tips t blank sparks) := by
  let u : Dot → Dot := fun x => (x.1,t-1-x.2)
  have undo : ∀ x, u (u x)=x := by
    intro x
    apply Prod.ext <;> simp only [u] <;> omega
  have flip := reindex (blockEven t ht even) u u undo undo (by
    intro x y e
    simp only [u,diag] at e ⊢
    omega)
  refine flip.same ?_ ?_
  · intro x
    simp only [u,region]
    omega
  · rintro ⟨i,j⟩ _
    have side : t-1-j=t-1 ↔ j=0 := by omega
    simp only [u,rightTip,leftTip,side]

theorem blockLow (t : Int) (ht : 3≤t) (odd : t%2=1) :
    Patch (region 2 (t+2) t 0) (tips t sparks (fun _ => 2)) := by
  refine fill (slide (blockEven (t-1) (by omega) (by omega)) (-1)) ?_ ?_ ?_
  · intro x h
    simp only [region] at h ⊢
    omega
  · rintro ⟨i,j⟩ h
    simp only [region] at h
    have nz : j≠0 := by omega
    have side : j+(-1)=t-1-1 ↔ j=t-1 := by omega
    simp only [rightTip,side]
    simp [tips,nz]
  · rintro ⟨i,j⟩ h n
    simp only [region] at h n
    simp only [tips,ite_eq_right (show j≠t-1 by omega),ite_eq_left (show j=0 by omega)] <;> omega

theorem blockHigh (t : Int) (ht : 3≤t) (odd : t%2=1) :
    Patch (region 2 (t+4) t 1) (tips t (fun k => bit (k=3 ∨ k=5)) blank) := by
  refine (slide (Patch.rope (peel 2 t (by omega) odd)) 2).same ?_ ?_
  · intro x
    simp only [box,region]
    omega
  · rintro ⟨i,j⟩ _
    have last : endRow 2 t=5 := by
      rw [endRow,ite_eq_right (show t≠1 by omega)]
      decide
    have side : j+2=2+t-1 ↔ j=t-1 := by omega
    simp only [rightTip,last,show (2:Int)+1=3 by decide]
    rw [capCount 3 5 (2+t-1) i (j+2) (by decide)]
    simp only [side]

end Thin.Fold
