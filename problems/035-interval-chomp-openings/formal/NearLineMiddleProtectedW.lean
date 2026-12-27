import NearLineMiddleProtectedOdd
namespace NearPass.Guarded
open Interval NearRim Band Hall
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem oddGood (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (u : W a c r P) : Loss a c off P := by
  have := s.width; have := s.offset
  refine step s (I:=OddState a c) ?_ ⟨r,u⟩
  rintro Q ⟨r,v⟩
  refine ⟨r,v.toCore,free s ll hl v.toCore (fun _ => v.prev) (.inr v.el),?_⟩
  intro x l p
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  by_cases k : j<a
  · by_cases m : j<c-2
    · by_cases e : j=0 ∨ T a Q j%2=1
      · have t := v.low s ll m p e; exact .inl (done t.1 t.2)
      exact v.repair s m p (by omega) (by omega)
    exact .inl (done (survives v.toCore.c0 (by omega) (by omega))
      (mixed s hh v.toCore v.eb v.ec (by omega) k p))
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : a≤j)
  rw [show a+(a+i)=2*a+i by omega] at p ⊢
  by_cases n : 0<i
  · exact v.cutC s p n
  have eq : a+(a-1)=2*a-1 := by omega
  have t := mixed s hh v.toCore v.eb v.ec (i:=a-1) (by omega) (by omega) (by rw [eq]; exact v.last)
  rw [eq,swapped] at t
  rw [show 2*a+i=2*a by omega]
  exact .inl (done (survives v.last (by omega) (by omega)) t)

#print axioms oddGood
end
end NearPass.Guarded
