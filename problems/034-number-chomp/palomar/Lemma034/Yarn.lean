module

public import Lemma034.YarnGrid

@[expose] public section

namespace Chomp.Loom
open Numbers Series Box Band Table
variable {Z : Chain.Net} {D : Grid Z} {J i j t : Nat} {u : Cell → Nat} {f : Nat → Nat}

namespace Yarn

theorem count_map {n m : Nat} (g : Nat → Nat) (b : ∀ i, i<m → g i<n)
    (uniq : ∀ i j, i<m → j<m → g i=g j → i=j) (P Q : Pool)
    (e : ∀ z, P z ↔ ∃ i, (i<m ∧ Q i) ∧ z=g i) :
    num n P=num m Q := by
  have h : num m (fun i => i<m ∧ Q i)=num m Q :=
    Chain.boxeq fun _ hi => ⟨And.right,fun q => ⟨hi,q⟩⟩
  exact (Chain.mapped g (fun _ v => v.1) (fun i v => b i v.1) e
    (fun i j p q => uniq i j p.1 q.1)).trans h

theorem count_slots {n m : Nat} (g : Nat → Nat) (b : ∀ i, i<m → g i<n)
    (uniq : ∀ i j, i<m → j<m → g i=g j → i=j) :
    num n (fun z => ∃ i, i<m ∧ z=g i)=m := by
  refine (count_map g b uniq _ (fun _ => True) ?_).trans (Box.all m)
  exact fun _ => ⟨fun ⟨i,p,e⟩ => ⟨i,⟨p,trivial⟩,e⟩,fun ⟨i,p,e⟩ => ⟨i,p.1,e⟩⟩

theorem above (h : t<D.count) : 10+t<D.length := by unfold Grid.length; omega

theorem active (h : i≤Z.n) : D.good (.raw (.act i)) := h

theorem names (r : Readout D J u f) (a : i≤Z.n) (b : j≤Z.n)
    (e : coin u i=coin u j) : i=j := by
  have h := r.key _ _ (active a) (active b) e
  exact Row.act.inj (Cell.raw.inj h)

theorem hit (r : Readout D J u f) (a : i≤Z.n) (b : t<D.count) :
    hits (D.rows u) (coin u i) (f (10+t)) ↔ D.on i t := by
  rw [coin,r.hit _ _ (active a) (above b)]
  change (10≤10+t ∧ D.on i (10+t-10)) ↔ _
  rw [Nat.add_sub_cancel_left]
  exact ⟨And.right,fun p => ⟨by omega,p⟩⟩

theorem cols_inj (r : Readout D J u f) (a : i<D.count) (b : j<D.count)
    (e : f (10+i)=f (10+j)) : i=j :=
  Nat.add_left_cancel (r.tab _ _ (above a) (above b) e)

theorem filter_cols (r : Readout D J u f) (P Q : Pool)
    (e : ∀ i, i<D.count → (P (f (10+i)) ↔ Q i)) :
    num (6*J) (fun z => D.cols f z ∧ P z)=num D.count Q := by
  apply count_map (fun i => f (10+i)) (fun _ a => r.hi _ (above a))
    (fun _ _ => cols_inj r)
  intro z
  constructor
  · rintro ⟨⟨i,b,rfl⟩,p⟩
    exact ⟨i,⟨b,(e i b).mp p⟩,rfl⟩
  rintro ⟨i,⟨b,p⟩,rfl⟩
  exact ⟨⟨i,b,rfl⟩,(e i b).mpr p⟩

theorem single (r : Readout D J u f) (a : i≤Z.n) :
    num (6*J) (Table.one (D.rows u) (D.cols f) (coin u i))=num D.count (D.on i) :=
  filter_cols r (hits (D.rows u) (coin u i)) _ (fun _ => hit r a)

theorem paired (r : Readout D J u f) (a : i≤Z.n) (b : j≤Z.n) :
    num (6*J) (two (D.rows u) (D.cols f) (coin u i) (coin u j)) =
      num D.count (fun t => D.on i t ∧ D.on j t) := by
  unfold two
  apply filter_cols r
  intro k c
  rw [hit r a c,hit r b c]

theorem restricted (r : Readout D J u f) (a : i≤Z.n) (b : j≤Z.n) :
    num (6*J) (two (D.rows u) (rest (D.rows u) (D.cols f) (coin u Z.n))
      (coin u i) (coin u j)) = num D.count (fun t => ¬D.on Z.n t ∧ D.on i t ∧ D.on j t) := by
  unfold two rest
  simp only [and_assoc]
  apply filter_cols r
  intro k c
  rw [hit r (Nat.le_refl _) c,hit r a c,hit r b c]

end Yarn

namespace Readout
variable (r : Readout D J u f)
include r

theorem num_tops : num (6*J) (D.tops f)=D.length :=
  Yarn.count_slots f r.hi r.tab

theorem num_cols : num (6*J) (D.cols f)=D.count :=
  Yarn.count_slots (fun i => f (10+i)) (fun _ h => r.hi _ (Yarn.above h))
    (fun _ _ => Yarn.cols_inj r)

theorem print : Table.Print (D.rows u) (D.vars u) (D.cols f) J (coin u Z.n) Z (coin u) where
  key := ⟨Z.n,Nat.le_refl _,rfl⟩
  bound := fun _ ⟨i,h,e⟩ => ⟨.raw (.act i),h,e⟩
  slots i h :=
    ⟨⟨i,Nat.le_of_lt h,rfl⟩,fun e => Nat.ne_of_lt h (Yarn.names r
      (Nat.le_of_lt h) (Nat.le_refl _) e)⟩
  index _ _ h g := Yarn.names r (Nat.le_of_lt h) (Nat.le_of_lt g)
  cover := by
    rintro _ ⟨i,h,rfl⟩ ne
    have neq : i≠Z.n := fun e => ne (congrArg (coin u) e)
    exact ⟨i,Nat.lt_of_le_of_ne h neq,rfl⟩
  dim := by rw [Yarn.single r (Nat.le_refl _)]; exact D.gate
  row i h := by rw [Yarn.single r (Nat.le_of_lt h)]; exact D.row i h
  head i h := by
    rw [Yarn.paired r (Nat.le_of_lt h) (Nat.le_refl _)]
    exact D.head i h
  link i j a b ne := by
    rw [Yarn.restricted r (Nat.le_of_lt a) (Nat.le_of_lt b)]
    exact D.link i j a b ne
  small := by
    rintro i j k a b c ij ik jk _ ⟨⟨⟨t,q,rfl⟩,_⟩,v,w⟩ h
    exact D.few i j k (Nat.le_of_lt a) (Nat.le_of_lt b) (Nat.le_of_lt c) ij ik jk t q
      ((Yarn.hit r (Nat.le_of_lt a) q).mp v)
      ((Yarn.hit r (Nat.le_of_lt b) q).mp w)
      ((Yarn.hit r (Nat.le_of_lt c) q).mp h)

end Readout
end Chomp.Loom
