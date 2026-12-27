import Mouth
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
variable {u : Nat}

theorem Mouth.wing (σ : Pass a c) (s : Mouth a c r m t P) (z : Flags a m u u P)
    (h : ¬top a P r) (k : t+1=m) : failed a c σ.J P (a+(r+t)) := by
  have := s.length; have := s.away; have := s.near; have := s.big; have := s.em
  let Q := drop2 a c P (r+1) (r+t)
  have d : r+1≠r+t := by omega
  have v : r+1<a := by omega
  have g (i) : top a Q i ↔ top a P i ∧ i<m-1 := by
    unfold Q; rw [s.onPair v d]
    refine ⟨fun p => ⟨p.1,?_⟩,fun p => ⟨p.1,by have := p.2; omega⟩⟩
    have := p.2
    by_cases l : i=r
    · exact False.elim (h (l ▸ p.1))
    exact Nat.lt_of_not_ge fun y => s.empty i y (by omega) p.1
  have q : Book a c r m [r+1,r+t] Q := (s.ready v d).low
    (fun i p => by have := (g i).mp p; omega)
  have f : intactTo a Q m := by intro i l; rw [q.list i (by omega)]; simp; omega
  have eq := z.few s.front s.size (b:=m-1) (by omega)
  have endC := ceilNum (by omega) g
  have law (x) (p : 0<x) (l : x<m) : left a Q x=x ∧
      right a r Q x+1+(if x=1 then 1 else 0)=m-x := by
    have r1 := q.right (Nat.le_of_lt l)
    simp only [missing,inBand,Nat.add_zero] at r1
    rw [ite_eq_left (show r+x≤r+t ∧ r+t<a by omega)] at r1
    refine ⟨by rw [left,popfull (P:=T a Q) (fun _ _ h => f _ (by omega)),Nat.sub_zero],?_⟩
    split at r1 <;> split <;> omega
  have w : pair a r Q 1 := by
    obtain ⟨r1,r2⟩ := law 1 (by omega) (by omega)
    rw [ite_eq_left (rfl : 1=1)] at r2
    unfold pair; omega
  refine played.snd (i:=r+1) ?_ s.toParams s.front v (by omega) d
  refine single σ (P:=Q) (w:=1) (r:=r) (m:=m) ⟨⟨q.toDeck,by omega,rfl,?_,w,
    s.cross f,q.middleFee (by omega) ?_⟩,f 1 (by omega),f 2 (by omega),?_,.inl rfl,
    (g 0).mpr ⟨s.front.get (by omega),by omega⟩,by omega⟩
  · exact fun i l => f i (by omega)
  · simp only [missing,inBand,Nat.add_zero]; split <;> split <;> omega
  intro i l p
  obtain ⟨k,g⟩ := pair.ext s.toParams l p
  obtain ⟨r1,r2⟩ := law _ k g
  unfold pair at p
  split at r2 <;> omega
#print axioms Mouth.wing
end
end Layers
