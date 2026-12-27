module

public import Lemma034.HeddleSwap

@[expose] public section

namespace Chomp.Loom.Heddle
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {D : Grid Z} {J i j k t x y : Nat} {u : Cell → Nat} {f : Nat → Nat}
variable {c d : Cell} {r : Chomp.Loom.Row}

def extras (D : Grid Z) (u : Cell → Nat) : Pool :=
  fun x => ∃ c, D.good c ∧ extra c ∧ x=u c

noncomputable def changeLabel (D : Grid Z) (u : Cell → Nat) (x : Nat) : Nat := by
  classical
  exact if r : D.rows u x then u (twin D (Classical.choose r)) else x

theorem tag_iff : i∈tags ↔ i<9 := by
  simp [tags]
  omega

theorem below : 9<D.length := by unfold Grid.length; omega

theorem below_col (a : i<D.count) : 10+i<D.length := by unfold Grid.length; omega

theorem whole (D : Grid Z) (f : Nat → Nat) (i : Nat) :
    D.tops f i ↔ see f tags i ∨ D.cols f i ∨ aux f i := by
  constructor
  · rintro ⟨j,b,rfl⟩
    by_cases a : j<9
    · exact .inl ⟨j,tag_iff.mpr a,rfl⟩
    by_cases e : j=9
    · exact .inr (.inr (congrArg f e))
    unfold Grid.length at b
    exact .inr (.inl ⟨j-10,by omega,congrArg f (by omega)⟩)
  rintro (⟨j,t,rfl⟩|⟨j,b,rfl⟩|e)
  · exact ⟨j,loc t,rfl⟩
  · exact ⟨_,below_col b,rfl⟩
  exact ⟨9,below,e⟩

variable (h : Readout D J u f)
include h

theorem on_label (a : D.good c) : changeLabel D u (u c)=u (twin D c) := by
  classical
  have b : D.rows u (u c) := ⟨c,a,rfl⟩
  rw [changeLabel,dite_eq_left b]
  obtain ⟨g,e⟩ := Classical.choose_spec b
  rw [h.key _ _ g a e.symm]

theorem label_pair : pairOn (D.rows u) (changeLabel D u) := by
  rintro _ ⟨c,a,rfl⟩
  obtain ⟨g,n,r⟩ := has_twin a
  rw [on_label h a,on_label h g,r]
  exact ⟨⟨_,g,rfl⟩,fun e => n (h.key _ _ g a e),rfl⟩

theorem total : num (6*J) (D.rows u)%2=0 := by
  let w := changeLabel D u
  have p : paired (D.rows u) (fun x y => w x=y ∧ w y=x) := by
    refine ⟨?_,fun _ _ e => And.symm e,fun _ _ _ _ _ _ a b => a.1.symm.trans b.1⟩
    intro i a
    obtain ⟨g,_,e⟩ := label_pair h i a
    exact ⟨w i,g,rfl,e⟩
  apply twins p _ (fun i a e => (label_pair h i a).2.1 e.1)
  rintro _ ⟨c,a,rfl⟩
  exact h.lo _ a

theorem mark : into (D.rows u) (spot u) ink := by
  refine ⟨fun i a => ⟨_,inkDot a,rfl⟩,?_⟩
  intro i a j b e
  exact Cell.dot.inj (h.key _ _ (inkDot a) (inkDot b) e)

theorem alone (a : i∈ink) (b : j∈tags) : hits (D.rows u) (spot u i) (f j) ↔ i=j :=
  (h.hit _ _ (inkDot a) (loc b)).trans (show j=i ↔ i=j from eq_comm)

theorem away (a : D.good c) :
    ¬see (spot u) ink (u c) ↔ ∀ i∈ink, c≠.dot i := by
  constructor
  · exact fun n i b e => n ⟨i,b,congrArg u e.symm⟩
  rintro n ⟨i,b,e⟩
  exact n i b (h.key _ _ a (inkDot b) e.symm)

theorem pair_tags (a : D.rows u x) (n : ¬see (spot u) ink x) :
    D.rows u (changeLabel D u x) ∧ changeLabel D u x≠x ∧
    changeLabel D u (changeLabel D u x)=x ∧ ¬see (spot u) ink (changeLabel D u x) ∧
    ∀ i∈tags, hits (D.rows u) x (f i) ↔ hits (D.rows u) (changeLabel D u x) (f i) := by
  obtain ⟨l,b,e⟩ := label_pair h x a
  refine ⟨l,b,e,?_⟩
  obtain ⟨c,g,rfl⟩ := a
  rw [on_label h g]
  have t := (away h g).mp n
  have v := (has_twin g).1
  refine ⟨(away h v).mpr (twin_avoid g t),?_⟩
  intro i k
  rw [h.hit _ _ g (loc k),h.hit _ _ v (loc k)]
  exact twin_tags g t k

theorem pair_extra (a : extras D u x) :
    extras D u (changeLabel D u x) ∧ x≠changeLabel D u x ∧
    changeLabel D u (changeLabel D u x)=x ∧
    ∀ i, D.cols f i ∨ aux f i →
      (hits (D.rows u) x i ↔ hits (D.rows u) (changeLabel D u x) i) := by
  obtain ⟨c,g,l,rfl⟩ := a
  obtain ⟨_,n,e⟩ := label_pair h _ ⟨_,g,rfl⟩
  refine ⟨?_,n.symm,e,?_⟩
  · rw [on_label h g]
    exact ⟨_,(has_twin g).1,(twin_extra g l).1,rfl⟩
  intro i b
  obtain ⟨j,k,rfl⟩ := (whole D f i).mpr (.inr b)
  rw [on_label h g,h.hit _ _ g k,h.hit _ _ (has_twin g).1 k]
  exact (twin_extra g l).2 j

theorem pos : into (D.tops f) f tags :=
  ⟨fun _ b => ⟨_,loc b,rfl⟩,fun _ a _ b e => h.tab _ _ (loc a) (loc b) e⟩

theorem wc : apart (see f tags) (D.cols f) := by
  rintro _ ⟨i,a,rfl⟩ ⟨j,b,e⟩
  have := h.tab _ _ (loc a) (below_col b) e
  have := small a
  omega

theorem wd : apart (see f tags) (aux f) := by
  rintro _ ⟨i,a,rfl⟩ e
  have := h.tab _ _ (loc a) below e
  have := small a
  omega

theorem cd : apart (D.cols f) (aux f) := by
  rintro _ ⟨i,a,rfl⟩ e
  have := h.tab _ _ (below_col a) below e
  omega

theorem dnt : num (6*J) (aux f)%2=1 := by
  rw [Fan.single (h.hi 9 below) (show aux f (f 9) from rfl) (fun _ _ a => a)]

end Chomp.Loom.Heddle
