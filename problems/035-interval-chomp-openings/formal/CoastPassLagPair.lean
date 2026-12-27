import CoastPassLagShape
namespace Screen.Coast.Narrow.Tandem
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
variable {u v w : Nat}

theorem separated (h : link k n i j z) (g : link k n i j t) (d : j<i)
    (_l : i≤n) (e : i%2=0) (o : j%2=1) (b : n≤k) :
    z=t ∨ z+1<t ∨ t+1<z := by
  rcases h with h|h|h|h <;> rcases g with g|g|g|g <;> omega

theorem Strip.next (sz : Bounds a c k n) (h : Strip a c k n i j u v w P)
    (z : Nat) (g : link k n i j z) (p : P (3*a+z)) (q : P (3*a+(z+1)))
    {u' v' w' : Nat} (l : 3≤u') (b : u'≤j) (d : i≤v') (s : v'<w')
    (r : w'≤n+2) (o : u'%2=1) (e : v'%2=0) (f : w'%2=0)
    (left : u'=min u z)
    (right : (z≤n ∧ v'=max v (z+1) ∧ w'=w) ∨ (k+v+2≤z ∧ v'=v ∧ w'=min w (z-k))) :
    Strip a c k n i j u' v' w' (duo a c P (3*a+z) (3*a+(z+1))) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  have :=h.ul;have :=h.un;have :=h.vn;have :=h.wn;have :=h.uo;have :=h.ve;have :=h.we
  have :=h.l;have :=h.m;have :=h.r;have :=h.o;have :=h.e
  have zw : 3≤z ∧ (z<n ∨ k<z ∧ z<a) := by rcases g with g|g|g|g <;> omega
  let R:=duo a c P (3*a+z) (3*a+(z+1))
  have keep (t) (r : t≤a) (q : t≠z) (q' : t≠z+1) : R (3*a+t) ↔ P (3*a+t) :=
    ⟨fun p=>p.1.1,fun q=>⟨⟨q,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine ⟨CrestPass.kept sz.toSize h.f (by omega) (by omega),
    (keep 0 (by omega) (by omega) (by omega)).mpr h.q0,
    (keep 1 (by omega) (by omega) (by omega)).mpr h.q1,
    (keep 2 (by omega) (by omega) (by omega)).mpr h.q2,
    h.l,h.m,d,h.o,h.e,l,b,s,r,o,e,f,fun p=>h.low p.1.1,fun p=>h.high p.1.1,
    ?_,fun t a b=>(keep t (by omega) (by omega) (by omega)).mpr (h.mid t a b),?_,
    two (by omega) (by omega) (by omega) (by omega) p q (by omega) h.d c⟩
  · intro t m
    have ne:=separated g m h.l h.m h.e h.o (by omega)
    by_cases eq : z=t
    · subst t;exact iff_of_false (fun p=>p.1.2 (.inl rfl)) (fun p=>p.2 (.inl rfl))
    have t' : t<a := by rcases m with m|m|m|m <;> omega
    change R _ ↔ R _
    rw [keep _ (by omega) (by omega) (by omega),keep _ (by omega) (by omega) (by omega)]
    exact h.pair _ m
  intro t l
  rw [duo_eq,h.top t l];unfold Gone D
  by_cases m : t≤n
  · omega
  rcases right with b|b <;> omega

#print axioms Strip.next
end
end Screen.Coast.Narrow.Tandem
