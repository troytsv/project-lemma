import Berth
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
variable {e : Nat}

theorem Pier.moveB (σ : Pass a c) (s : Pier a c r m e P) (v : i<a) (p : T a P i) : failed a c σ.J P (a+i) := by
  have := s.first; have := s.big; have := s.away
  by_cases k : i≤1
  · have := (s.rest i (by omega)).mp p; exact s.opening σ (by omega)
  by_cases z : e=0
  · by_cases t : i=m
    · exact s.band0 σ v p (j:=m+1) (by omega) (by omega) (by omega) z (by omega)
    exact s.band0 σ v p (Nat.le_refl _) (by omega) t z (by omega)
  by_cases t : i=r
  · exact s.band1 σ v p (j:=r-1) (by omega) (by omega) (by omega) (by omega) (by omega) (.inr t)
  exact s.band1 σ v p (by omega) (Nat.le_refl _) t (by omega) (by omega) (.inl rfl)

theorem Pier.high (s : Pier a c r m e P) (u : r≤i) (p : top a P i)
    (v : r≤j) (q : top a P j) (d : i≠j) :
    Pier a c r m e (duo a c P (2*a+i) (2*a+j)) := by
  have := s.length; have := s.big
  have y := (s.touch i j).mpr ⟨q,Ne.symm d⟩
  let Q := duo a c P (2*a+i) (2*a+j)
  have e1 (k) (l : k<a) : T a Q k ↔ T a P k :=
    ((keepAB a c j (cut a c P (2*a+i))).2 _ l).trans ((keepAB a c i P).2 _ l)
  have g : totalB a Q=totalB a P := popEq (fun _ _ l => e1 _ l)
  have := s.upLoss u p; have := (s.stay (by omega)).upLoss v y
  have := s.evenH
  refine ⟨(s.stay (by omega)).stay (by omega),s.big,s.first,?_,
    fun k l => (e1 k (by omega)).trans (s.rest _ l),?_,?_,by unfold duo; omega⟩
  · exact congrArg (·%2) g |>.trans s.par
  · intro k l
    unfold duo
    rw [(s.stay (by omega)).touch j k,s.touch i k,s.row k l,and_iff_left (by omega),and_iff_left (by omega)]
  rcases s.terminal with t|⟨f,b,k,u⟩
  · exact .inl ((e1 _ (by omega)).mpr t)
  exact .inr ⟨f,b,k,fun z w => (e1 _ (by omega)).trans (u z w)⟩

theorem pier (σ : Pass a c) (s : Pier a c r m e P) : Loss a c σ.J P := by
  refine σ.steps (F:=Pier a c r m e) s (fun _ q => σ.intact q.toParams q.floor) (n:=3*a) (fun _ q => q.bound) ?_
  intro Q z x p ih
  by_cases k : x<a
  · exact z.floorMove σ k
  by_cases k : x<2*a
  · obtain ⟨i,rfl⟩ : ∃ i, x=a+i := ⟨x-a,by omega⟩
    exact z.moveB σ (by omega) p
  obtain ⟨i,rfl⟩ : ∃ i, x=2*a+i := ⟨x-2*a,by omega⟩
  have h : top a Q i := p
  by_cases j : i<r
  · obtain ⟨rfl,v⟩ := (z.row i j).mp h
    have l := z.lone v
    have := z.big; have := z.away; have := z.length
    apply reply (y:=2) ⟨z.floor _ (by omega),by unfold D; omega⟩
    rw [z.fall (by omega)]
    exact l.after σ (by omega) l.att
  obtain ⟨t,b,_,q,d⟩ := popOther (by omega) (z.topLt h) h z.evenH
  have y := (z.touch i t).mpr ⟨q,d⟩
  exact reply y (ih _ y (z.high (by omega) h b q (Ne.symm d)))
#print axioms pier
end
end Layers
