module

public import Lemma040.GLGeo
public import Lemma040.GLTight

@[expose] public section

namespace Capacity16.Grid
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2400

variable {T : Family} {w : Mask → Nat} {m h i j z b : Nat} {X Y R U : Mask}

theorem hub_facts (hi : i ∈ hubs) :
    i ∈ center ∧ opp i ∈ hubs ∧ opp (opp i) = i ∧ i ≠ opp i ∧ (∀ j ∈ hubs, j = i ∨ j = opp i) :=
  (show ∀ l ∈ hubs, l ∈ center ∧ opp l ∈ hubs ∧ opp (opp l) = l ∧ l ≠ opp l ∧
    (∀ j ∈ hubs, j = l ∨ j = opp l) by decide) i hi

theorem View.one_hub (d : View T w m h) (x : X ∈ T)
    (hi : i ∈ hubs) (ix : i ∈ X) (hj : j ∈ hubs) (jx : j ∈ X) : i = j := by
  have l : i ∈ core X := mem_inter.mpr ⟨ix,(hub_facts hi).1⟩
  have r : j ∈ core X := mem_inter.mpr ⟨jx,(hub_facts hj).1⟩
  obtain ⟨c,e⟩ := card_eq_one.mp (d.tri X x).1
  rw [e] at l r
  exact (mem_singleton.mp l).trans (mem_singleton.mp r).symm

/-- A triple off the six diagonals, with its doubled strip R and its missing cell z on R. -/
structure Fault (T : Family) (X : Mask) (i : Nat) (R : Mask) (z : Nat) : Prop where
  mem : X ∈ T
  off : cell X ∉ lines
  hub : i ∈ hubs
  used : i ∈ X
  strip : R ∈ side i
  onR : z ∈ R
  two : (cell X ∩ R).card = 2
  hole : z ∉ cell X
  miss : ∀ L ∈ lines, z ∈ L → Disjoint (cell X) L
  unique : ∀ a ∈ cell X, a ∉ R → ∀ b ∈ cell X, b ∉ R → a = b
  across : ∀ a ∈ cell X, a ∉ R → ∀ C ∈ side (opp i), a ∈ C → z ∈ C

theorem View.fault (d : View T w m h) (x : X ∈ T) (off : cell X ∉ lines) :
    ∃ i R z, Fault T X i R z := by
  obtain ⟨i,hi,ix,R,hr,z,zr,two,hole,miss,uniq,other⟩ := off_shape d x off
  exact ⟨i,R,z,x,off,hi,ix,hr,zr,two,hole,miss,uniq,other⟩

theorem Fault.isCell (f : Fault T X i R z) : z ∈ cells :=
  (show ∀ j ∈ hubs, ∀ C ∈ side j, C ⊆ cells by decide) i f.hub R f.strip f.onR

theorem Fault.unit (f : Fault T X i R z) (d : View T w m h) : h = 2 ∧ w X = 1 := by
  have le : (cell X ∩ R).card * w X ≤ h := by
    rw [← d.balanced i f.hub R f.strip]
    exact single_le_sum (f := fun Y => (cell Y ∩ R).card * w Y)
      (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨f.mem,f.used⟩)
  rw [f.two] at le
  have := d.pos X f.mem
  have := d.lim
  omega

/-- Its two visits exhaust the strip on its hub. -/
theorem Fault.alone (f : Fault T X i R z) (d : View T w m h) (y : Y ∈ T) (iy : i ∈ Y)
    (ne : Y ≠ X) : Disjoint (cell Y) R := by
  have inc : ({Y,X} : Family) ⊆ tower T i := by
    intro L hl
    rcases mem_insert.mp hl with e | e
    · subst L; exact mem_filter.mpr ⟨y,iy⟩
    rw [mem_singleton] at e
    subst L
    exact mem_filter.mpr ⟨f.mem,f.used⟩
  have le : (∑ S ∈ ({Y,X} : Family), (cell S ∩ R).card * w S) ≤ h := by
    rw [← d.balanced i f.hub R f.strip]
    exact sum_le_sum_of_subset inc
  rw [sum_insert (by simpa only [mem_singleton] using ne),sum_singleton,f.two] at le
  apply disjoint_left.mpr
  intro u uy ur
  have p : 0 < (cell Y ∩ R).card :=
    card_pos.mpr ⟨u,mem_inter.mpr ⟨uy,ur⟩⟩
  have := Nat.mul_pos p (d.pos Y y)
  have := d.lim
  have := d.pos X f.mem
  omega

theorem Fault.absent (f : Fault T X i R z) (d : View T w m h)
    (y : Y ∈ T) (iy : i ∈ Y) : z ∉ cell Y := by
  by_cases e : Y = X
  · exact e.symm ▸ f.hole
  exact fun p => disjoint_left.mp (f.alone d y iy e) p f.onR

theorem Fault.all_off (f : Fault T X i R z) (d : View T w m h)
    (y : Y ∈ T) (iy : i ∈ Y) : cell Y ∉ lines := by
  intro line
  have ne : Y ≠ X := by rintro rfl; exact f.off line
  have hit := (show ∀ l ∈ hubs, ∀ A ∈ side l, ∀ D ∈ lines, (D ∩ A).Nonempty
    by decide) i f.hub R f.strip _ line
  obtain ⟨u,p⟩ := hit
  exact disjoint_left.mp (f.alone d y iy ne) (mem_inter.mp p).1 (mem_inter.mp p).2

theorem Fault.through (f : Fault T X i R z) (d : View T w m h) (y : Y ∈ T)
    (zy : z ∈ cell Y) : (cell Y ∉ lines ∧ opp i ∈ Y) ∨ (cell Y ∈ lines ∧ tag Y = tag X) := by
  have no : i ∉ Y := fun iy => f.absent d y iy zy
  by_cases line : cell Y ∈ lines
  · have diff : core X ≠ core Y := by
      intro eq
      have hx : i ∈ core X := mem_inter.mpr ⟨f.used,(hub_facts f.hub).1⟩
      rw [eq] at hx
      exact no (mem_inter.mp hx).1
    exact Or.inr ⟨line,((d.agree X f.mem Y y (f.miss _ line zy)).resolve_left diff).symm⟩
  obtain ⟨j,U,b,p⟩ := d.fault y line
  rcases (hub_facts f.hub).2.2.2.2 j p.hub with l | l
  · exact (no (l ▸ p.used)).elim
  exact Or.inl ⟨line,l ▸ p.used⟩

/-- One hub is insufficient. The extra point X itself is already using this tag. -/
theorem Fault.other (f : Fault T X i R z) (d : View T w m h) :
    ∃ Y U b, Fault T Y (opp i) U b := by
  by_contra bad
  have inc : insert X (crossing T z) ⊆ T.filter (fun Y => tag Y = tag X) := by
    intro Y hy
    rcases mem_insert.mp hy with e | e
    · subst Y; exact mem_filter.mpr ⟨f.mem,rfl⟩
    obtain ⟨yt,zy⟩ := mem_filter.mp e
    rcases f.through d yt zy with ⟨off,oi⟩ | ⟨_,p⟩
    · obtain ⟨j,U,b,g⟩ := d.fault yt off
      have eq := d.one_hub yt g.hub g.used (hub_facts f.hub).2.1 oi
      exact (bad ⟨Y,U,b,eq ▸ g⟩).elim
    exact mem_filter.mpr ⟨yt,p⟩
  have le : (∑ Y ∈ insert X (crossing T z), w Y) ≤ m :=
    le_trans (sum_le_sum_of_subset inc) (d.tm X f.mem)
  rw [sum_insert (fun h : X ∈ crossing T z => f.hole (mem_filter.mp h).2),d.visits z f.isCell] at le
  have := d.pos X f.mem
  omega

end Capacity16.Grid
