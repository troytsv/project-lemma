import LastAlign
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

theorem full (s : Full a c r P) (e : bot a P%2=0) :
    Loss a c off P ↔ ok a r P := by
  induction d : count P (2*a) using Nat.strongRecOn generalizing P with
  | ind k ih =>
    have aux (i) (u : i<a) (t : T a P i) :
        Loss a c off (cut a c P (a+i)) ↔ ok a r (cut a c P (a+i)) := by
      have lt : count (cut a c P (a+i)) (2*a)<count P (2*a) :=
        size_down (P:=P) (Q:=cut a c P (a+i)) (x:=a+i) (fun _ w => w.1) t (fun v => v.2 (.inl rfl)) _ (by omega)
      exact ih _ (d ▸ lt) (s.shrink i) (by rw [intact,e]) rfl
    constructor
    · intro w
      have h := fun i => alert s e i w
      refine ⟨?_,h,fun i => exception s e i w⟩
      apply Classical.byContradiction; intro n
      obtain ⟨i,l,u,g⟩ := toEven s n h
      exact (recursion.mp w).2 ⟨a+i,u,(aux _ l u).mpr g⟩
    intro g
    refine recursion.mpr ⟨fun h => h,?_⟩
    rintro ⟨x,p,w⟩
    by_cases u : x<a
    · by_cases v : x≤r
      · rcases (testA s.toField v u p).mp w with h|⟨d,b,t,j⟩
        · omega
        have := s.er
        exact g.2.1 ⟨x,b,v,d,t,by omega⟩
      obtain ⟨y,q,h,j,z⟩ := late s e g (by omega) u p w
      have lt : count (duo a c P x y) (2*a)<count P (2*a) :=
        size_down (fun _ t => t.1.1) p (fun q => q.1.2 (.inl rfl)) _ (by omega)
      exact (recursion.mp w).2 ⟨y,q,(ih _ (d ▸ lt) h j rfl).mpr z⟩
    obtain ⟨i,rfl⟩ : ∃ i, x=a+i := ⟨x-a,by omega⟩
    have t : T a P i := p
    have := s.bound _ p
    have h : i<a := by omega
    have m := ((aux _ h t).mp w).1
    have := g.1
    by_cases s1 : i<r
    · have := ld s.toRange s1 t; omega
    have := hd s.toRange (by omega) h t
    omega

#print axioms full
#print axioms late
#print axioms toEven
#print axioms align

end
end Layers
