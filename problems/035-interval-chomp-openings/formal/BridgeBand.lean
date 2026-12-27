import Deflect
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
variable {J : Mark}

theorem Veil.transfer (s : Veil a c r m J) (h : Span a c r m P) :
    Loss a c J P ↔ Loss a c off P ∧ ¬J P := by
  induction k : count P (2*a+r) using Nat.strongRecOn generalizing P with
  | ind b ih =>
    by_cases n : LowBoard a c r P
    · rw [s.lowTest n,n.ordinary,and_assoc]
    have aux (x) (p : P x) :
        Loss a c J (cut a c P x) ↔ Loss a c off (cut a c P x) ∧ ¬J (cut a c P x) :=
      ih _ (k ▸ dropSize a c p _ (h.bound x p)) (h.stable x) rfl
    constructor
    · intro w
      obtain ⟨g,u⟩ := recursion.mp w
      refine ⟨recursion.mpr ⟨fun t => t,?_⟩,g⟩
      rintro ⟨x,p,q⟩
      by_cases e : J (cut a c P x)
      · exact u (s.replace h n e p q)
      exact u ⟨x,p,(aux x p).mpr ⟨q,e⟩⟩
    rintro ⟨w,t⟩
    refine recursion.mpr ⟨t,?_⟩
    rintro ⟨x,p,q⟩
    exact (recursion.mp w).2 ⟨x,p,((aux x p).mp q).1⟩

theorem Veil.attack (s : Veil a c r m J) (h : Base a c r m P) (d : 0<x) (u : x<m) :
    Loss a c J (cut a c P x) ↔ Loss a c off (cut a c P x) := by
  have := s.coord; have := s.away
  have t : Span a c r m (cut a c P x) := by
    refine ⟨⟨h.stay x,fun _ v => Nat.lt_trans (cutFloor h.toCeiling (by omega) v).1 u⟩,?_⟩
    intro j k p
    have f := p.2; have := s.eq
    unfold D at f; omega
  have z : ¬J (cut a c P x) := fun e =>
    s.fresh (fun _ _ k => h.floor _ (by omega)) ((s.fixed (.inl (by omega))).mp e)
  exact (s.transfer t).trans (and_iff_left z)

theorem Veil.arch (s : Veil a c r m J) (h : Arch a c r m P) (n : ¬T a P r) :
    Loss a c J P := by
  have := s.coord
  have f : Span a c r m P := by
    refine ⟨h.toRoof,?_⟩
    intro j k p
    by_cases u : j<r
    · have := h.lowEnd j u p; omega
    have d : j≠r := by rintro rfl; exact n p
    omega
  have q := h.nh
  obtain ⟨j,d,u,p⟩ := popPoint (show high a r P≠0 by omega)
  have z : j≠r := by rintro rfl; exact n p
  exact (s.transfer f).mpr ⟨Layers.arch h,s.complete (f.rail (by omega) u p).2⟩

theorem Veil.star (s : Veil a c r m J) (h : Star a c r m P) :
    Loss a c J P := by
  have := s.coord
  have f : Span a c r m P := by
    refine ⟨h.toRoof,?_⟩
    intro j k p
    by_cases u : j<r
    · have := h.lowEnd j u p; omega
    have := h.highEnd j (by omega) k p; omega
  exact (s.transfer f).mpr ⟨Layers.star h,s.fresh (h.names h.C0)⟩

#print axioms Veil.transfer
#print axioms Veil.attack

end
end Layers
