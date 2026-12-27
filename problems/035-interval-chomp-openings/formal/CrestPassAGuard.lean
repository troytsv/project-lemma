import CrestPassAN
namespace Current.Wide.Arch.CrestPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

namespace Incline
open CoastPass

theorem guardA (sz : Size a c k n) (e : n%2=0) (l : 10≤n) (w : 3*n≤k+1)
    (h : Fan a c k n i P) (v : x≤3*a) : ¬goodAt a c off P x := by
  have :=sz.sum;have :=sz.offset;have :=h.atI
  have initialRoom : Room a c (3*a+1) P := by
    refine ⟨h.f.toReady,?_⟩
    intro z r b
    by_cases g : z<3*a
    · exact h.f.haveAt _ r g
    rw [show z=3*a+0 by omega]
    exact (h.q _ (.inl (by omega)) (by omega)).mpr (by omega)
  by_cases d : x=3*a
  · subst x;exact (zero sz e initialRoom (by omega)).reject
  by_cases g : x<2*a
  · exact fun p=>initialRoom.clear sz (by omega) ⟨x,g,p⟩
  have diag (t) (u : 1≤t) (b : t≤n) (p : t≤i) (q : t=n → P (3*a+n)) :
      Answer a c P (2*a+t) (2*a+k+t) := by
    apply pairD sz e h.f u b
    intro z r
    by_cases z' : z=n-1
    · rw [z'];exact h.link.mp (q (by omega))
    exact (h.q z (.inl (by omega)) (by omega)).mpr (by omega)
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a≤x)
  by_cases t0 : t=0
  · subst t;exact (CoastPass.basePair sz e h.f).reject
  by_cases tn : t=n
  · subst t;exact ((CoastPass.basePair sz e h.f).flip (by unfold D;omega)).reject
  by_cases b : t<n
  · by_cases g : t≤i
    · exact (diag t (by omega) (by omega) g (by omega)).reject
    exact skipD sz e l w h (by omega) b
  by_cases r : t≤k
  · exact (plain sz e h.f (by omega) r).reject
  obtain ⟨p,rfl⟩:=Nat.exists_eq_add_of_le (by omega : k≤t)
  by_cases g : i<p
  · by_cases t : p=n
    · exact (north sz e l w h (by omega : p≤n) (.inl ⟨g,.inl ⟨t,rfl⟩⟩)).reject
    exact (north sz e l w h (by omega : p≤n) (.inl ⟨g,.inr ⟨by omega,rfl⟩⟩)).reject
  by_cases v : p=n → P (3*a+n)
  · rw [←Nat.add_assoc]
    exact ((diag p (by omega) (by omega) (by omega) v).flip (by unfold D;omega)).reject
  have pn : p=n := Classical.byContradiction fun t=>v (fun f=>False.elim (t f))
  have z : ¬P (3*a+n) := fun s=>v (fun _=>s)
  by_cases t : i=n+2
  · exact (north sz e l w h (by omega : p≤n)
      (.inr ⟨by omega,z,pn,.inl ⟨t,rfl⟩⟩)).reject
  exact (north sz e l w h (by omega : p≤n)
    (.inr ⟨by omega,z,pn,.inr ⟨t,rfl⟩⟩)).reject

#print axioms guardA
end Incline
end
end Current.Wide.Arch.CrestPass
