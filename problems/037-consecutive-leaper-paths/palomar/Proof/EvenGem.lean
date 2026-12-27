module

public import Proof.Lines

@[expose] public section

namespace Thin.Gem
open ThinWrap

private def tone (t : Int) := 1-t%2

private def pairWing (r t : Int) (b : Bool) :=
  extend (tilted r (tone t) t b) (axial r (tone t) t)

private def suffixWing (r l : Int) (b : Bool) : Wing := fun a p =>
  ∃ t, l ≤ t ∧ t < r ∧ pairWing r t b a p

private def middleRows (r i : Int) : Mask := fun p =>
  matrix r p ∧ p.1-p.2 ≤ i ∧ p.2-p.1 ≤ i

private def offsets (t : Int) (p : V) : Prop :=
  p.2-p.1=2*t+1 ∨ p.2-p.1=2*t+3 ∨ p.1-p.2=2*t+1 ∨ p.1-p.2=2*t+3

private theorem pairView (r t : Int) (b : Bool) (a : Int) (p : V) :
    pairWing r t b a p ↔ a=tone t ∧ site r p ∧
      (offsets t p ∨ b=true ∧ t=1 ∧ band r p) := by
  cases b <;> simp [pairWing,extend,tilted,axial,sector,strip,crossStrip,
    facet,band,site,offsets] <;> omega

private theorem ownPair {r t : Int} (b : Bool) (ht : 0 ≤ t) :
    free (tilted r (tone t) t b) (axial r (tone t) t) := by
  intro a p h k
  simp only [tilted,axial,sector,strip,crossStrip,facet,band,Prod.swap] at h k
  omega

-- In the same diamond consecutive starting indices differ by at least
-- two. Only t=1 can also use the middle ladder.
private theorem separatePairs {r t s : Int} (b : Bool) (ht : 0 ≤ t) (lt : t < s) :
    free (pairWing r t b) (pairWing r s b) := by
  intro a p h k
  obtain ⟨c,_,x⟩ := (pairView r t b a p).mp h
  obtain ⟨d,_,y⟩ := (pairView r s b a p).mp k
  unfold tone at c d
  have gap : t+2 ≤ s := by omega
  simp only [offsets,band] at x y
  omega

-- For absolute difference 2k+1 the selected start is k or k-1.
-- The sole missing case k=0 in colour 0 is precisely the optional band.
private theorem suffixView (r : Int) (hr : 3 ≤ r) (b : Bool) (a : Int) (p : V) :
    suffixWing r 0 b a p ↔ panels r a p ∧ (b=true ∨ ¬(a=0 ∧ band r p)) := by
  constructor
  · rintro ⟨t,ht,_,h⟩
    obtain ⟨c,u,x⟩ := (pairView r t b a p).mp h
    unfold tone at c
    refine ⟨⟨by omega,u⟩,?_⟩
    rcases x with x | ⟨g,_⟩
    · right
      rintro ⟨z,_,d⟩
      unfold offsets at x
      omega
    · exact Or.inl g
  · rintro ⟨⟨bits,u⟩,allow⟩
    by_cases bad : a=0 ∧ band r p
    · have active := allow.resolve_right (fun h => h bad)
      refine ⟨1,by omega,by omega,(pairView r 1 b a p).mpr ?_⟩
      exact ⟨bad.1,u,Or.inr ⟨active,rfl,bad.2⟩⟩
    have address : ∃ k : Int, 0 ≤ k ∧ k < r ∧ (p.2-p.1=2*k+1 ∨ p.1-p.2=2*k+1) := by
      unfold site at u
      by_cases order : p.1 ≤ p.2
      · exact ⟨(p.2-p.1)/2,by omega⟩
      · exact ⟨(p.1-p.2)/2,by omega⟩
    obtain ⟨k,lo,hi,d⟩ := address
    by_cases chosen : a=tone k
    · refine ⟨k,lo,hi,(pairView r k b a p).mpr ⟨chosen,u,Or.inl ?_⟩⟩
      unfold offsets
      omega
    · unfold tone at chosen
      have pos : 1 ≤ k := by
        by_cases zero : k=0
        · exact False.elim (bad ⟨by omega,u,by omega⟩)
        · omega
      refine ⟨k-1,by omega,by omega,(pairView r (k-1) b a p).mpr ⟨?_,u,Or.inl ?_⟩⟩
      · unfold tone
        omega
      · unfold offsets
        omega

private theorem exits (r i : Int) (par : r%2=0) :
    exitAt r (tone (r-i)) (top (r-i)) (r,r-i) ∧
    exitAt r (tone (r-i)) (far r (r-i)) (i-1,0) ∧
    exitAt r (tone (r-i)) (top (r-i)).swap (r-(i-1),r) ∧
    exitAt r (tone (r-i)) (far r (r-i)).swap (0,i) := by
  refine ⟨⟨.inl rfl,?_⟩,⟨.inr (.inr (.inr rfl)),?_⟩,
    ⟨.inr (.inr (.inl rfl)),?_⟩,⟨.inr (.inl rfl),?_⟩⟩
  all_goals
    unfold leave
    split <;> simp only [top,far,Prod.swap,sigma,tone,Prod.mk.injEq] at * <;>
      (first | omega | simp <;> omega)

-- Start with the single common diagonal. At step i attach one diagonal
-- to each end, using the two slopes with index r-i.
private theorem partialChain {r i : Int} (hr : 3 ≤ r) (par : r%2=0)
    (b : Bool) (lo : 0 ≤ i) (hi : i ≤ r) :
    Arc r (middleRows r i) (suffixWing r (r-i) b) (.base (i,0)) (.base (r-i,r)) := by
  by_cases zero : i=0
  · subst i
    refine (even_L hr par (i:=0) (by omega) (by omega)).change ?_ ?_ rfl ?_
    · intro p
      simp only [eLow,middleRows,matrix]
      omega
    · intro a p
      constructor
      · exact fun h => False.elim h
      · rintro ⟨t,g,k,_⟩
        omega
    · rw [Int.sub_zero]
  have prev := partialChain (i:=i-1) hr par b (by omega) (by omega)
  have low := even_L hr par lo hi
  have high := even_H hr par lo hi
  have ht : 0 ≤ r-i := by omega
  have lt : r-i < r := by omega
  have up := slope (tone (r-i)) b hr ht lt
  have down := crossSlope (tone (r-i)) ht lt
  obtain ⟨p,q,u,v⟩ := exits r i par
  have dis : free (pairWing r (r-i) b) (suffixWing r (r-(i-1)) b) := by
    rintro a x cur ⟨s,g,k,h⟩
    exact separatePairs b ht (show r-i < s by omega) a x cur h
  have initial := low.glue up p (fun _ _ e => e) (fun _ _ e _ => e)
  have left := initial.glue prev q (by
    intro x h k
    simp only [either,blanks,or_false,eLow,middleRows] at h k
    omega) (by
    rintro a x (e | f) g
    · exact False.elim e
    · exact dis a x (.inl f) g)
  have right := left.glue down u (fun _ _ e => e) (by
    rintro a x ((e | f) | g) j
    · exact False.elim e
    · exact ownPair b ht a x f j
    · exact dis a x (.inr j) g)
  have joined := right.glue high v (by
    intro x h k
    simp only [either,blanks,or_false,eLow,eHigh,middleRows] at h k
    omega) (fun _ _ _ e => e)
  refine joined.change ?_ ?_ rfl rfl
  · intro x
    simp only [either,blanks,or_false,eLow,eHigh,middleRows,matrix]
    omega
  · intro a x
    simp only [extend,absent,false_or,or_false]
    constructor
    · rintro ((f|⟨s,g,k,m⟩)|j)
      · exact ⟨r-i,by omega,lt,.inl f⟩
      · exact ⟨s,by omega,k,m⟩
      · exact ⟨r-i,by omega,lt,.inr j⟩
    · rintro ⟨s,g,k,m⟩
      by_cases eq : s=r-i
      · subst s
        rcases m with e | e
        · exact .inl (.inl e)
        · exact .inr e
      · exact .inl (.inr ⟨s,by omega,k,m⟩)
termination_by i.toNat
decreasing_by omega

theorem even_chain {r : Int} (hr : 3 ≤ r) (par : r%2=0) (b : Bool) :
    Arc r (matrix r) (if b then panels r else exceptBand r) (.base (r,0)) (.base (0,r)) := by
  refine (partialChain (i:=r) hr par b (by omega) (by omega)).change ?_ ?_ rfl ?_
  · intro p
    simp only [middleRows,matrix]
    omega
  · intro a p
    rw [show r-r=0 by omega,suffixView r hr b a p]
    cases b <;> simp [exceptBand]
  · rw [show r-r=0 by omega]

end Thin.Gem
