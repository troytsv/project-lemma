import ArchGatePillar
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Gate
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
variable {d L e z p : Nat}
theorem Face.flat (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1)
    (h : Face a c k n d L p g r P) (cap : ∀ y, P y → y≤4*a+L)
    (u : ¬P (4*a-1)) (t : d=k → L=k-2) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=h.width
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,z⟩
  have q:=cap _ z.1
  by_cases e:x=3*a+1
  · subst x
    have v:=h.beam s o ((h.line (3*a+3) (by omega) (by omega)).mpr (by omega))
      (by omega) (by omega) u (by intro y d b g;have :=cap y g;omega)
    exact (v.flip (by unfold D;omega)).reject z
  by_cases m:x≤3*a+k ∨ 4*a≤x
  · exact h.cover s o w (by intro g y p;have :=cap y p;have :=h.width;omega)
      (by omega) e m (by intro e;have :=t e;omega) z
  have a₁:x≠4*a-1:=fun h=>u (h ▸ z.1)
  exact (h.beam s o z.1 (by omega) (by omega) u
    (by intro y l g p;have :=cap y p;omega)).reject z

/-- An edge with one missing Q and H. -/
structure Edge (a c k n d r : Nat) (P : Pos) : Prop extends
    Face a c k n d (d-1) 1 n r P where
  bound : ∀ y, P y → y<4*a+d
  which : (d=k ∧ (r=1 ∨ r=2 ∨ r=n-1)) ∨ (d=k-2 ∧ 3≤r ∧ r≤n-2)

theorem Edge.hn (s : Size a c k n) (h : Edge a c k n d r P) : P (4*a-1) := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=h.which
  rw [show 4*a-1=3*a+k+n by omega,h.mask n (by omega) (by omega)]
  omega

theorem Edge.inner (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1)
    (h : Edge a c k n (k-2) r P) : Answer a c P (4*a-1) (2*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=h.which
  let Q:=cut a c P (4*a-1)
  have p:Room a c (3*a+n) Q:=⟨h.toReady.keep s (by omega),
    fun i l u=>⟨h.haveAt i l u,by unfold D;omega⟩⟩
  refine ⟨h.hn s,turn s o w p (fun q=>Nat.lt_irrefl _
    ((h.layer _ (by omega) (by omega)).mp q.1).1)
    ⟨(h.layer _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩
    (fun t=>t.2 (.inl rfl)) (by omega : 3≤r) (by omega) ?_⟩
  intro i l u
  unfold cut
  rw [h.mask _ (by omega) (by omega),and_iff_left (by unfold D;omega)]
  omega
#print axioms Face.flat
#print axioms Edge.inner
end Gate
end
end Current.Wide.Arch

