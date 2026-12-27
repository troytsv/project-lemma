module

public import Proof.Bowl
public import Proof.Skirts

@[expose] public section

namespace Thin.Fold

namespace Cap
variable {r m : Int} (C : Cap r m)

theorem layer {q : Dot} {s : Bool} (h : Use (C.links s) q) :
    C.turn (face (r-1) s q.1) q.2 := by
  obtain ⟨z,g,rfl⟩ := Batch.uses.mp h
  have e : face (r-1) s (between s z.1)=face r s z.1 := by
    cases s <;> simp [face,between] <;> omega
  exact e.symm ▸ (show C.turn (face r s z.1) z.2 from g)

theorem order {k j : Int} {s : Bool} (h : C.turn (face r s k) j) :
    C.links s (k,j-1) (between s k,j) ∧ C.links s (k,j) (between s k,j) :=
  ⟨⟨(k,j),h,.inl rfl,rfl⟩,⟨(k,j),h,.inr rfl,rfl⟩⟩

theorem inDomain {p q : Dot} {s : Bool} (h : C.links s p q) : 0≤p.2 ∧ p.2<m := by
  obtain ⟨z,l,t,rfl⟩ := h
  unfold enabled turn at l
  rcases t with rfl|rfl <;> (try dsimp) <;> omega

theorem separated {i j : Int} (a : C.cross i) (b : C.cross j) : i+1≠j := by
  unfold cross at *
  omega

end Cap
namespace Design
variable {r m a k i j : Int} (D : Design r m a)

def horizontal := either (D.T.links false) (D.B.links true)
def fixed := either D.horizontal D.outer

theorem capacity (k : Int) :
    2*k≥D.T.h-D.T.l ∨ 2*(r-1-k)≥D.B.h-D.B.l := by
  have := D.packed;omega

theorem gap (k i : Int) :
    ¬D.T.hole k i ∨ ¬D.B.hole (r-1-k) i := by
  have := D.capacity k
  unfold Cap.hole;omega

theorem disjoint : Apart (D.T.links false) (D.B.links true) := by
  intro q l h
  have x := D.T.deep D.lower D.upper (D.T.layer l)
  have y := D.B.deep D.lower D.upper (D.B.layer h)
  have := D.capacity q.1
  simp [face] at x y;omega

theorem arcKey {q} (h : Use D.horizontal q) :
    D.T.turn q.1 q.2 ∨ D.B.turn (r-1-q.1) q.2 := by
  rcases use_either.mp h with g|g
  · exact .inl (D.T.layer g)
  exact .inr (D.B.layer g)

theorem reserve : Apart D.horizontal D.outer := by
  intro q l h
  have := D.sizes
  have := D.outerKey q h
  have e := D.arcKey l
  unfold Cap.turn at e;omega

theorem fixedSpan : Span r m a D.fixed :=
  (((D.T.batch a D.lower D.upper false).span).join
    (D.B.batch a D.lower D.upper true).span D.disjoint).join D.outerSpan D.reserve

theorem hCount (k i : Int) : Tally (D.horizontal (k,i)) (D.T.size k i+D.B.size (r-k) i) :=
  D.disjoint.sum (D.T.pins a D.lower D.upper false _ _) (D.B.pins a D.lower D.upper true _ _)

theorem hOuter {p : Dot} (h : m≤p.2) : Tally (D.horizontal p) 0 := by
  apply Tally.zero
  rintro q (e|e)
  · have := D.T.inDomain e;omega
  have := D.B.inDomain e;omega

/-- Discard precisely the interior of each horizontal chain.
    The exterior rails follow their own local occupancy rule. -/
def slot (k i : Int) :=
  0≤k ∧ k<r ∧
    ((i=0 ∧ D.L.bar k=1) ∨ (i=m-1 ∧ D.R.bar k=1) ∨
      (1≤i ∧ i≤m-2 ∧ ¬D.T.hole k i ∧ ¬D.B.hole (r-1-k) i))

instance (k i : Int) : Decidable (D.slot k i) := by unfold slot;infer_instance

theorem slotFits (h : D.slot k i) : 0≤k ∧ k<r ∧ 0≤i ∧ i<m := by
  have := D.large
  unfold slot at h;omega

theorem noHoles (h : D.slot k i) : ¬D.T.hole k i ∧ ¬D.B.hole (r-1-k) i := by
  have := D.T.edges
  have := D.B.edges
  unfold slot Cap.hole at h
  unfold Cap.hole; omega

theorem innerSlot (lo : 0≤k) (hi : k<r) (l : 1≤i) (h : i≤m-2) :
    D.slot k i ↔ ¬D.T.hole k i ∧ ¬D.B.hole (r-1-k) i := by
  exact ⟨fun w => D.noHoles w,fun w => ⟨lo,hi,.inr (.inr ⟨l,h,w⟩)⟩⟩

theorem border (lo : 0≤k) (hi : k<r) : D.slot k 0 ↔ D.L.bar k=1 := by
  have := D.large
  unfold slot;omega

theorem farBorder (lo : 0≤k) (hi : k<r) : D.slot k (m-1) ↔ D.R.bar k=1 := by
  have := D.large
  unfold slot;omega

def needed (k i : Int) := bit (D.slot (k-1) i)+bit (D.slot k i)

theorem vacancies (k i : Int) (l : 1≤i) (h : i≤m-2) :
    bit (D.slot k i) =
      if 0≤k ∧ k<r then 1-bit (D.T.hole k i)-bit (D.B.hole (r-1-k) i) else 0 := by
  have := D.gap k i
  unfold bit
  by_cases e : 0≤k ∧ k<r
  · rw [ite_eq_left e]
    have w := D.innerSlot e.1 e.2 l h
    by_cases f : D.T.hole k i
    · have g : ¬D.B.hole (r-1-k) i := this.resolve_left (fun z => z f)
      simp [w,f,g]
    by_cases g : D.B.hole (r-1-k) i <;> simp [w,f,g]
  have z : ¬D.slot k i := fun x => e ⟨x.1,x.2.1⟩
  rw [ite_eq_right z,ite_eq_right e]

theorem lowSide (k : Int) :
    bit (D.slot k 0)=D.L.bar k ∧ bit (D.slot k (m-1))=D.R.bar k := by
  have := D.L.limits k
  have := D.R.limits k
  by_cases e : 0≤k ∧ k<r
  · simp only [bit,D.border e.1 e.2,D.farBorder e.1 e.2]
    constructor <;> split <;> omega
  have := D.L.outside k (by omega)
  have := D.R.outside k (by omega)
  have z (i : Int) : ¬D.slot k i := fun x => e ⟨x.1,x.2.1⟩
  unfold bit;rw [ite_eq_right (z 0),ite_eq_right (z (m-1))]
  omega

end Design
end Thin.Fold
