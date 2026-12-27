import RookPair
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
theorem Lace.oddCase (σ : Pass a c) (s : Lace a c r m t y j P) (h : y%2=1)
    (v : y≤t) (k : j<r+y) : Loss a c σ.J P := by
  have := s.big; have := s.last; have := s.away; have := s.length; have := s.k
  have := s.l; have := s.u; have := s.v; have := s.em
  have b : pair a r P y := by
    obtain ⟨l,q⟩ := s.bits (x:=y) (by omega) (by omega)
    rw [ite_eq_right (show ¬y<y by omega)] at l
    rw [ite_eq_left v,ite_eq_right (show ¬r+y≤j by omega)] at q
    unfold pair; omega
  have charge : fee a r m y P := by
    have u0 := s.count (l:=y) (u:=m) (by omega) (by omega)
    have v0 := s.count (l:=m) (u:=r) (by omega) (by omega)
    simp only [missing,inBand,Nat.add_zero] at u0 v0
    rw [ite_eq_left (show y≤y ∧ y<m by omega)] at u0
    rw [ite_eq_right (show ¬(m≤y ∧ y<r) by omega),
      ite_eq_right (show ¬(m≤a-1 ∧ a-1<r) by omega),
      ite_eq_right (show ¬(m≤r+t ∧ r+t<r) by omega)] at v0
    unfold fee centers
    split at v0 <;> omega
  have pre : intactTo a P y :=
    fun i h => (s.list i (by omega)).mpr (by simp; omega)
  have g : Bright a c r m y P :=
    ⟨s.toDeck,by omega,h,pre,b,(s.broad s.big rfl
      (fun i h => by have := (s.row i).mp h; omega)).1,charge⟩
  refine g.openEnd σ ((s.row 0).mpr (by omega)) ?_ (fun i => (s.row i).mp) ?_
  · intro x l p
    obtain ⟨u1,u2⟩ := pair.ext s.toParams l p
    have f := (s.bits u1 u2).1
    have := p.1
    rw [s.topCount]
    split at f <;> omega
  · rw [s.list _ (by omega)]; simp

theorem Rook.evenLow (σ : Pass a c) (s : Rook a c r m t P) (v : t+3=m) (b : y<t) (g : 0<y)
    (p : y%2=0) : failed a c σ.J P (a+y) := by
  have := s.big; have := s.away; have := s.length; have := s.em; have := s.cm
  have y0 : y<a := by omega
  have h := s.base.up (x:=a+y) (by omega)
  let Q := cut a c (tuck a r P) (a+y)
  have m0 : m-2<m := by omega
  have lo : left a Q (m-2)+1=m-2 := by
    have e := losePop (l:=0) (u:=m-2) (c:=c) (by omega) (s.kept y (by omega)) (by omega) (by omega)
    change left a Q (m-2)+1=left a (tuck a r P) (m-2) at e
    rw [(s.bits m0).1] at e
    exact e
  have hi := (s.bits m0).2
  rw [ite_eq_right (show ¬m-2≤t by omega)] at hi
  have r1 : right a r Q (m-2)=1 := by
    unfold right Q; rw [keepPop (by omega) y0 (by omega)]
    unfold right at hi; omega
  have n : num a (cut a c Q (m-2))=y := by
    rw [h.prefixC m0,Gap.add _ (j:=y) (by omega) (by omega),
      pop0 (l:=y) (r:=m-2) (by
        intro j l _ t1; have := cutB s.base.toCeiling y0 t1; omega),
      popfull (P:=top a Q) (l:=0) (r:=y) (by intro i _ u; exact ⟨(s.hull (by omega)).mpr (.inl (by omega)),by unfold D; omega⟩)]
    omega
  apply reply (y:=m-2) ⟨s.floor _ (by omega),by unfold D; omega⟩
  rw [s.fall (by omega)]
  refine Base.arch σ (P:=Q) h m0 ⟨by omega,by omega⟩
    ((topMove y0 s.posA).mpr ⟨s.kept _ (by omega),by omega⟩) (by omega) ?_
  intro z
  have := (s.atB (i:=a-1) (by omega)).mp z.1.1.1; omega
end
end Layers
