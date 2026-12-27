import RookZero
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
variable {L : List Nat}

theorem Book.broad (s : Book a c r m L P) (sz : 6≤m) (l : L.length=4)
    (v : ∀ i, top a P i → i<m) : transverse a r m P ∧ 4<totalB a P := by
  have := s.length; have := s.away
  have := missLe (l:=m) (u:=r) L
  have := missLe (l:=0) (u:=a) L
  exact ⟨s.back v (by omega),s.many (by omega)⟩

theorem Book.fourFlat (σ : Pass a c) (s : Book a c r m L P) (sz : 6≤m) (l : L.length=4)
    (v : ∀ i, top a P i → i<m) (b0 : T a P 0) (b1 : T a P 1)
    (h : safe a r P) (n : num a P%2=0) : Loss a c σ.J P :=
  flatRoof σ ⟨s.toDeck,s.paid (by have := missLe (l:=m) (u:=r) L; omega),h,(s.broad sz l v).1,b0,b1,(s.broad sz l v).2,n⟩

theorem Rook.oddSpare (σ : Pass a c) (s : Rook a c r m t P) (l : reserveB r m t i) (p : T a P i)
    (e : above a r P%2=1) : failed a c σ.J P (a+i) := by
  have := s.big; have := s.last; have := s.length; have := s.away; have := s.em
  unfold reserveB at l
  have b : i<a := by omega
  have u : m-1<a := by omega
  have y := s.lowB (i:=m-1) (by omega)
  have f := s.more b u p y (by omega)
  let Q := drop2 a c P i (m-1)
  have n (j) : top a Q j ↔ j<m-3 ∨ j=m-2 := by
    unfold Q; rw [s.onPair b u]
    by_cases g : j<r
    · rw [s.bottom j g]; omega
    refine iff_of_false ?_ (by omega)
    intro p
    have := s.topLt p.1
    have := s.upper _ (by omega) p.1
    omega
  have k : Book a c r m [i,m-1,a-1,r+t] Q := f.low (fun j h => by have := (n j).mp h; omega)
  apply reply ((topMove b u).mpr ⟨y,by omega⟩)
  refine k.fourFlat σ s.big rfl (fun j h => by have := (n j).mp h; omega)
    ((k.list 0 (by omega)).mpr (by simp; omega)) ((k.list 1 (by omega)).mpr (by simp; omega)) ?_ ?_
  · intro x l0 d
    have := (pair.ext s.toParams l0 d).2
    obtain ⟨r1,r2⟩ := d
    have p1 : left a Q x=x := by
      rw [left,popfull (P:=T a Q) (fun _ _ h => (k.list _ (by omega)).mpr (by simp; omega)),Nat.sub_zero]
    obtain ⟨j,l1,d1,p2⟩ := popPoint (show right a r Q x≠0 by omega)
    have g := (k.list j d1).mp p2; simp at g
    have w := k.right (x:=x) (by omega)
    simp only [missing,inBand,Nat.add_zero] at w
    rw [ite_eq_left (show r+x≤i ∧ i<a by omega),ite_eq_right (show ¬(r+x≤m-1 ∧ m-1<a) by omega),
      ite_eq_left (show r+x≤a-1 ∧ a-1<a by omega),ite_eq_left (show r+x≤r+t ∧ r+t<a by omega)] at w
    omega
  rw [num,Gap.add _ (j:=m-3) (by omega) (by omega),
    popfull (l:=0) (r:=m-3) (P:=top a Q) (fun j _ k => (n j).mpr (.inl k)),
    popSingle (x:=m-2) (by omega) (by omega) ((n _).mpr (.inr rfl))
      (by intro j l _ p; have := (n j).mp p; omega)]
  omega
end
end Layers
