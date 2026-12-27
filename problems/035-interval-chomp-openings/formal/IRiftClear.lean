import IRiftHit
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def freeLow (a s i : Nat) (x : Nat) := (2*a+s≤x ∧ x<2*a+i) ∨ x=3*a+(s-1)

theorem Rift.free (g : Zone a c r d m s) (b : Rift a c r d s i P) (u : tight a s m P)
    (w : win a c P x) : freeLow a s i x ∨ span (3*a+s) (3*a+i) x := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  have := b.large; have := b.small
  by_cases l : x<a
  · exact False.elim (b.shut g ⟨x,l,w⟩)
  by_cases h : 2*a≤x
  · by_cases y : x<2*a+s
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
      exact False.elim (b.C g (j:=j) (by omega) w.2)
    have k := b.ceiling g _ w.1
    unfold freeLow span
    by_cases p : 3*a+(i-m)≤x ∧ x<3*a+(s-1)
    · exact False.elim ((b.D g u p.1 p.2 w.1).block w.2)
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  by_cases k : j≤s
  · have z : weak a c s P := ⟨j,k,w⟩
    have := (b.stop g).mp z; unfold tight at u; omega
  by_cases y : j<r
  · exact False.elim ((b.second g (by omega) y w.1).block w.2)
  exact False.elim ((b.drop g.toShape (by omega) w.1 (by omega)).block w.2)

def rift (a c r d m s i : Nat) (P : Board) := Rift a c r d s i P ∧ tight a s m P

theorem clearRift (g : Zone a c r d m s) (h : i<r) (l : s<i) :
    Clearing a c off (rift a c r d m s i) (freeLow a s i) (span (3*a+s) (3*a+i)) (3*a+i) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  refine ⟨?_,?_,?_,fun _ _ v=>v,?_,?_,?_⟩
  · intro x v; unfold freeLow span at v; omega
  · intro x y v u; unfold freeLow span at v; unfold D at u; omega
  · intro x y v u; unfold span at v; unfold freeLow at u; unfold D; omega
  · intro Q b x w; exact b.1.free g b.2 w
  · intro Q b x v _
    unfold freeLow span at v
    have e : ds a (cut a c Q x) (s-1-m) (s-1)=ds a Q (s-1-m) (s-1) :=
      popEq (by intro z u y; exact and_iff_left (by unfold D; omega))
    refine ⟨b.1.after g (by omega),?_⟩
    unfold tight; rw [e]; exact b.2
  intro Q b z u p; unfold span at u
  refine ⟨2*a+s,.inl ⟨by omega,by omega⟩,b.1.front.2.2 _ p _ (.inr (by omega)) (by unfold D; omega),?_⟩
  intro y v; unfold span at v; unfold D; omega

end
end Isle
