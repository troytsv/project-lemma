import ArchLensWide
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Lens
open Profile CapeRead Relay Cape Mast
set_option maxHeartbeats 1800000
def strip (a n j : Nat) (P : Pos) :=
  pop P (3*a) (3*a+j)%2=0 ∧ pop P (4*a+(j-n)) (4*a+j)%2=0

theorem far (s : Size a c k n) (o : n%2=1) (d : n<k) (h : Room a c b P)
    (u : 3*a+n≤b) (l : n≤j) (r : j≤k+1) :
    goodAt a c off P (2*a+j) ↔ strip a n j P := by
  have :=s.offset;have :=s.sum;have :=s.wide;have :=s.big
  have e:pop P (3*a) (3*a+n)=n:=by
    rw [popfull (fun x t z=>h.haveAt _ (by omega) (by omega))];omega
  by_cases w : pop P (3*a) (3*a+j)%2=0
  case neg => exact iff_of_false (takeStart s o h u l r (by omega)).reject (fun t=>w t.1)
  have v : n<j := by by_cases b:j=n; · subst j;omega
                     omega
  have z:=wideFrame s o h u v r w
  rw [goodAt,and_iff_right (h.haveAt _ (by omega) (by omega)),strip,and_iff_right w,
    ←span_eq s v r]
  by_cases t : j=n+1
  case neg =>
    exact iffNoOne s o (foundation s o) z (fun p=>p.2 (by unfold D;omega))
  subst j
  constructor
  · intro p;apply Classical.byContradiction;intro ne
    obtain ⟨x,_,_,q,g⟩:=removeOne s z (by omega)
    exact (Interval.recursion.mp p).2 ⟨x,q,liftRoof s o (foundation s o) g⟩
  intro m
  have q : P (3*a+n) := by
    apply Classical.byContradiction;intro m₀
    rw [←Nat.add_assoc,pop,ite_eq_left (by omega),bit0 m₀] at w
    omega
  refine joinLong s o d (foundation s o) (support s o) (t:=n+1)
    ⟨z,by omega,by omega,fun y l r=>⟨h.haveAt _ (by omega) (by omega),
      by unfold D;omega⟩,?_,m⟩
  intro y l r
  by_cases l₀ : y<3*a+n
  · exact iff_of_true ⟨h.haveAt _ (by omega) (by omega),by unfold D;omega⟩ (by omega)
  by_cases l₁ : y=3*a+n
  · subst y;exact iff_of_true ⟨q,by unfold D;omega⟩ (by omega)
  exact iff_of_false (fun p=>p.2 (by unfold D;omega)) (by omega)
#print axioms far
end Lens
end
end Current.Wide.Arch

