module

public import Lemma028.SevenRows
public import Lemma028.SevenMarks

@[expose] public section

namespace Route7
open Seven Finset Reflection019

def dot (p x : V) := p.1*x.1 + p.2.1*x.2.1 + p.2.2.1*x.2.2.1 + p.2.2.2*x.2.2.2
def ev (t : ℤ) (p x : V) := t + dot p x

@[simp] theorem dot_plus (p x y : V) : dot p (plus x y) = dot p x + dot p y := by
  simp only [plus,dot]; ring
@[simp] theorem dot_minus (p x y : V) : dot p (minus x y) = dot p x - dot p y := by
  simp only [minus,dot]; ring
@[simp] theorem dot_times (p x : V) (k : ℤ) : dot p (times k x) = k * dot p x := by
  simp only [times,dot]; ring

theorem orient {α : Type} {L : List α} {x y : α} (hx : x ∈ L) (hy : y ∈ L) (ne : x ≠ y) :
    (x,y) ∈ pairs L ∨ (y,x) ∈ pairs L := by
  induction L with
  | nil => simp at hx
  | cons z zs ih =>
    simp only [pairs,List.mem_append]
    rcases List.mem_cons.mp hx with e|hx <;> rcases List.mem_cons.mp hy with f|hy
    · exact (ne (e.trans f.symm)).elim
    · exact Or.inl (Or.inl (List.mem_map.mpr ⟨_,hy,by rw [e]⟩))
    · exact Or.inr (Or.inl (List.mem_map.mpr ⟨_,hx,by rw [f]⟩))
    · exact (ih hx hy).imp Or.inr Or.inr

theorem incident {x y : V} {T : Chart} (hx : x ∈ T) (hy : y ∈ T) (ne : x ≠ y) :
    (x,y) ∈ ordered T ∧ plus x y ∈ sums T := by
  rcases orient hx hy ne with h|h
  · exact ⟨List.mem_append_left _ h,List.mem_map.mpr ⟨_,h,rfl⟩⟩
  · exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩),
      List.mem_map.mpr ⟨_,h,by simp only [plus,add_comm]⟩⟩

theorem duplicate {L : List (V × V)} {r s : V × V} (hr : r ∈ L) (hs : s ∈ L)
    (ne : r ≠ s) (eq : diff r = diff s) : r ∈ extras L ∨ s ∈ extras L := by
  induction L with
  | nil => simp at hr
  | cons z zs ih =>
    rw [extras]
    rcases List.mem_cons.mp hr with e|hr' <;> rcases List.mem_cons.mp hs with f|hs'
    · exact (ne (e.trans f.symm)).elim
    · subst z
      have mem : (zs.any fun q => diff r == diff q) = true := List.any_eq_true.mpr ⟨s,hs',beq_iff_eq.mpr eq⟩
      rw [ite_eq_left mem]
      exact Or.inl (by simp)
    · subst z
      have mem : (zs.any fun q => diff s == diff q) = true := List.any_eq_true.mpr ⟨r,hr',beq_iff_eq.mpr eq.symm⟩
      rw [ite_eq_left mem]
      exact Or.inr (by simp)
    · split
      · exact (ih hr' hs').imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
      · exact ih hr' hs'

def paint (f : V → ℤ) (e : Test) := Seven.mark (f e.1.1) (f e.1.2) (f e.2.1) (f e.2.2)
def labels (T : Chart) (t : ℤ) (p : V) := (T.map (ev t p)).toFinset

theorem recover {x : ℤ} {T : Chart} {t : ℤ} {p : V} (hx : x ∈ labels T t p) :
    ∃ z ∈ T, ev t p z=x := List.mem_map.mp (List.mem_toFinset.mp hx)

private theorem equalSums {T : Chart} {p : V}
    (force : ∀ r ∈ demandRows T, dot p r=0 → r=O) {u v : V} (hu : u ∈ sums T)
    (hv : v ∈ sums T) (he : dot p u=dot p v) : u=v := by
  have suc (a b : V) (h : (a,b) ∈ pairs (sums T)) (eq : dot p a = dot p b) : a=b := by
    have z := force (diff (a,b)) (List.mem_append_left _ (List.mem_map.mpr ⟨_,h,rfl⟩))
      (by simp [diff,eq])
    simpa [diff,minus,O,Prod.ext_iff,sub_eq_zero] using z
  by_contra ne
  exact ne ((orient hu hv ne).elim (fun h => suc _ _ h he) (fun h => (suc _ _ h he.symm).symm))

private theorem marked {T : Chart} {t : ℤ} {p a b c d : V}
    (force : ∀ r ∈ demandRows T, dot p r=0 → r=O)
    (hab : (a,b) ∈ extras (ordered T)) (hcd : (c,d) ∈ pairs T)
    (he : 2*ev t p a-ev t p c=2*ev t p b-ev t p d) :
    Seven.mark (ev t p a) (ev t p b) (ev t p c) (ev t p d) ∈
      ((marks T).map (paint (ev t p))).toFinset := by
  let e := ((a,b),(c,d))
  have mem : e ∈ events T := List.mem_flatMap.mpr ⟨_,hab,List.mem_map.mpr ⟨_,hcd,rfl⟩⟩
  have hz : row e = O := force _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,mem,rfl⟩)) (by
    simp only [e,row,diff,dot_minus,dot_times]
    unfold ev at he
    omega)
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨e,List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr hz⟩,rfl⟩)

/-- Every specialization under pressure kills a nonzero row. New equalities
of differences are detected by pair sums. A repeated formal difference only
needs testing against possible doubled lengths. -/
theorem pressure_rows {T : Chart} {t : ℤ} {p : V} (hf : ProgressionFree (labels T t p))
    (hc : Pressure (labels T t p)) (gateOK : (marks T).length ≤ 3) :
    ∃ r ∈ demandRows T, r ≠ O ∧ dot p r = 0 := by
  by_contra! fail
  have force : ∀ r ∈ demandRows T, dot p r=0 → r=O := by
    intro r hr he
    by_contra ne
    exact fail r hr ne he
  let f := ev t p
  let D := ((marks T).map (paint f)).toFinset
  have size : D.card ≤ 3 :=
    (List.toFinset_card_le _).trans (by rw [List.length_map]; exact gateOK)
  obtain ⟨a,b,x,y,c,d,h,ha0,hx0⟩ := demand hc D size
  obtain ⟨ha,hb,hx,hy,hc,hd,cd,ax,eq1,eq2⟩ := h
  have ay : a ≠ y := by
    intro h
    have e := hf x hx a ha b hb (by omega)
    omega
  have bx : b ≠ x := by
    intro h
    have e := hf a ha b hb y hy (by omega)
    omega
  obtain ⟨i,hi,rfl⟩ := recover ha
  obtain ⟨j,hj,rfl⟩ := recover hb
  obtain ⟨k,hk,rfl⟩ := recover hx
  obtain ⟨l,hl,rfl⟩ := recover hy
  obtain ⟨m,hm,rfl⟩ := recover hc
  obtain ⟨n,hn,rfl⟩ := recover hd
  have hij : i ≠ j := by rintro rfl; omega
  have hkl : k ≠ l := by rintro rfl; omega
  have hsum : plus i l = plus j k := by
    apply equalSums force (incident hi hl (fun h => ay (congrArg f h))).2
      (incident hj hk (fun h => bx (congrArg f h))).2
    rw [dot_plus,dot_plus]
    unfold ev at eq1 eq2
    omega
  simp only [plus,Prod.mk.injEq] at hsum
  rcases orient hm hn (fun h => cd (congrArg f h)) with mn|nm
  · have de : diff (i,j) = diff (k,l) := by simp only [diff,minus,Prod.mk.injEq]; omega
    have ne : (i,j) ≠ (k,l) := fun h => ax (congrArg f (Prod.mk.inj h).1)
    rcases duplicate (incident hi hj hij).1 (incident hk hl hkl).1 ne de with r|r
    · exact ha0 (marked force r mn eq1)
    · exact hx0 (marked force r mn eq2)
  · have de : diff (j,i) = diff (l,k) := by simp only [diff,minus,Prod.mk.injEq]; omega
    have ne : (j,i) ≠ (l,k) := fun h => ax (congrArg f (Prod.mk.inj h).2)
    rcases duplicate (incident hj hi hij.symm).1 (incident hl hk hkl.symm).1 ne de with r|r
    · have hh := marked force r nm eq1.symm
      rw [mark_rev] at hh
      exact ha0 hh
    · have hh := marked force r nm eq2.symm
      rw [mark_rev] at hh
      exact hx0 hh

end Route7
