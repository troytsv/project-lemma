import CoastPassLink
namespace Screen.Coast.Wing
open Interval Layers Current.Wide.Arch
open Screen.DuoPass
noncomputable section
variable {a c k n i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000


def flat (a c x : Nat) : Board := back a c x 1 (fun t=>x≠a ∧ t=0)
def raised (a c n x : Nat) : Board := back a c x a (fun t=>0<t ∧ (t<n-2 ∨ t=n-1))
def clear (a c n x : Nat) : Board := cut a c (raised a c n x) (5*a+(n-1))
def other (a x : Nat) := 6*a-3-x
def last (a c n x : Nat) : Board := duo a c (clear a c n x) (other a x) (4*a+1)

structure Dock (a c k : Nat) (P : Board) : Prop where
  floor : Room a c (4*a+1) P
  cap : ∀ z, P z → z<5*a+(k+2)

theorem Dock.shrink (s : Bounds a c k n) (d : Dock a c k P) (u : 4*a<x) :
    Dock a c k (cut a c P x) := by
  refine ⟨⟨d.floor.toReady.keep s.toSize (by omega),?_⟩,fun z v=>d.cap z v.1⟩
  intro t l v
  exact ⟨d.floor.haveAt _ l v,by unfold D;omega⟩

theorem supported (s : Bounds a c k n) (l : 1≤x) (u : 1≤y)
    (p : ∀ t, Q t → t<x ∧ t<y ∧ t<k+2) : Dock a c k (back a c x y Q) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine ⟨frontRoom s.region (by omega) ?_,?_⟩
  · refine ⟨?_,fun z b h=>.inl ⟨by omega,h,by omega,by omega⟩,?_⟩
    · rintro z (h|⟨w,_⟩)
      · exact h.2.1
      rw [show z=2*a+(z-2*a) by omega]
      exact fullAfter s.region (by omega) _
    intro z h i b d
    by_cases same : i=z
    · rwa [same]
    unfold D at d
    rcases h with ⟨r,_⟩|⟨r,t⟩
    · exact .inl ⟨by omega,b,by omega,by omega⟩
    have :=p _ t
    exact .inl ⟨by omega,b,by omega,by omega⟩
  rintro z (⟨b,_⟩|⟨_,t⟩)
  · omega
  have :=p _ t
  omega

theorem light (s : Bounds a c k n) (l : a-2≤x) : Dock a c k (flat a c x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  exact supported s (by omega) (by omega) (by rintro t ⟨_,r⟩;omega)

theorem heavy (s : Bounds a c k n) (l : a-2≤x) : Dock a c k (raised a c n x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  exact supported s (by omega) (by omega) (by rintro t ⟨_,r⟩;omega)

theorem clearDock (s : Bounds a c k n) (l : a-2≤x) : Dock a c k (clear a c n x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  exact (heavy s l).shrink s (by omega)

theorem finalDock (s : Bounds a c k n) (l : a-2≤x) (u : x<a) : Dock a c k (last a c n x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  exact ((clearDock s l).shrink (x:=other a x) s (by unfold other;omega)).shrink s (by omega)

#print axioms finalDock
end
end Screen.Coast.Wing
