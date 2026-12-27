module

public import Lemma034.HeddleReads

@[expose] public section

namespace Chomp.Loom.Heddle
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {D : Grid Z} {J i j k t x y : Nat} {u : Cell → Nat} {f : Nat → Nat}
variable {c d : Cell} {r : Chomp.Loom.Row}

variable {R : List Nat}

theorem left_top (a : D.cols f x) : D.tops f x := (whole D f x).mpr (.inr (.inl a))
theorem right_top (D : Grid Z) (a : aux f x) : D.tops f x :=
  (whole D f x).mpr (.inr (.inr a))

theorem no_center (v : R∈ports) (r : reads (D.rows u) (D.cols f) (aux f) f x R)
    (n : ¬reaches (D.rows u) (see f tags) x) : R=[9] ∨ R=[10] := by
  apply (untagged v).resolve_left
  rintro ⟨i,a,b⟩
  exact n ⟨_,⟨i,a,rfl⟩,(r.2.1 _ a).mpr b⟩

variable (h : Readout D J u f)
include h

theorem central (a : D.rows u x) (b : reaches (D.rows u) (see f tags) x) :
    ∃ R∈ports, reads (D.rows u) (D.cols f) (aux f) f x R := by
  rcases classify h a with v|v|v
  · exact False.elim ((active h v).2.1 b)
  · exact False.elim ((extra_info h v).2.2.1 b)
  exact v

theorem sides (a : D.rows u x) (n : ¬reaches (D.rows u) (see f tags) x)
    (l : reaches (D.rows u) (D.cols f) x) : ¬reaches (D.rows u) (aux f) x := by
  rcases classify h a with v|v|⟨R,b,z⟩
  · exact (active h v).2.2
  · obtain ⟨i,g,e⟩ := l
    rintro ⟨j,k,r⟩
    have eq := (extra_info h v).2.2.2 _ _ (left_top g) (right_top D k) e r
    exact cd h i g (eq.symm ▸ k)
  obtain ⟨i,g,e⟩ := l
  rintro ⟨j,k,r⟩
  have y := (z.2.2.1 i g).mp e
  have t := (z.2.2.2 j k).mp r
  rcases no_center b z n with rfl|rfl
  · exact (show 10∉[9] by decide) t
  exact (show 9∉[10] by decide) y

theorem ordinary : Ordinary (D.rows u) (D.cols f) (aux f) (D.vars u) (extras D u) f
    (changeLabel D u) := by
  refine ⟨fun _ => active h,?_,?_,fun _ => pair_extra h⟩
  · intro x e
    obtain ⟨g,n,v,r⟩ := extra_info h e
    exact ⟨g,n,v,fun i j a b => r i j (left_top a) (left_top b),
      fun i j a b => r i j (right_top D a) (right_top D b)⟩
  intro x a n e
  rcases classify h a with v|v|⟨R,b,z⟩
  · exact False.elim (e v)
  · exact .inr (.inr v)
  rcases no_center b z n with rfl|rfl
  · exact .inl fun i t => (z.2.2.1 i t).mpr (by decide)
  exact .inr (.inl fun i t => (z.2.2.2 i t).mpr (by decide))

theorem roster (cnt : num (6*J) (D.cols f)=D.count) :
    Roster (D.rows u) (D.tops f) (D.cols f) (aux f) J f (spot u) (changeLabel D u) :=
  ⟨pos h,whole D f,wc h,wd h,cd h,by rw [cnt]; exact D.odd,dnt h,total h,
    fun _ => supply h,fun _ => central h,fun _ => sides h,mark h,fun _ a _ b => alone h a b,
    fun _ a _ n => pair_tags h a n⟩

/- A single relabelled involution serves on both subsets of rows. -/
theorem realize (cnt : num (6*J) (D.cols f)=D.count) :
    ∃ w M p, Roster (D.rows u) (D.tops f) (D.cols f) (aux f) J f (spot u) w ∧
      Ordinary (D.rows u) (D.cols f) (aux f) (D.vars u) M f p :=
  ⟨_,_,_,roster h cnt,ordinary h⟩

end Chomp.Loom.Heddle
