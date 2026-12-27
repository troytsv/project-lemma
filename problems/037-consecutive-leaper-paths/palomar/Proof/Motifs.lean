module

public import Proof.Strings
public import Proof.Facet
public import Proof.ClipS

@[expose] public section
namespace Thin.Gem
open ThinWrap

def eLow (r i : Int) : Mask := fun p => matrix r p ∧ p.1-p.2=i
def eHigh (r i : Int) : Mask := fun p => matrix r p ∧ p.2-p.1=i

def oLow (r i : Int) : Mask := fun p =>
  matrix r p ∧ (p.1+p.2)%2=1 ∧ r-1-2*i≤p.1 ∧ p.1≤r-2*i

def oHigh (r i : Int) : Mask := fun p =>
  matrix r p ∧ (p.1+p.2)%2=0 ∧ 2*i≤p.2 ∧ p.2≤2*i+1

def strip (r t : Int) (useBand : Bool) : Mask := fun p =>
  facet r t p ∨ (useBand=true ∧ t=1 ∧ band r p)

def crossStrip (r t : Int) : Mask := fun p => facet r t p.swap

def punched (r : Int) : Wing := fun a p => panels r a p ∧ ¬(a=0 ∧ p=(2*r,2*r-1))

def exceptBand (r : Int) : Wing := fun a p => panels r a p ∧ ¬(a=0 ∧ band r p)

def tilted (r a t : Int) (useBand : Bool) := sector a (strip r t useBand)
def axial (r a t : Int) := sector a (crossStrip r t)

theorem slope {r t : Int} (a : Int) (useBand : Bool) (hr : 3≤r) (h : 0≤t) (j : t<r) :
    Arc r blanks (tilted r a t useBand) (.port a (top t)) (.port a (far r t)) := by
  apply portArc
  by_cases y : useBand=true ∧ t=1
  · obtain ⟨rfl,rfl⟩ := y
    exact (rail_insert hr).same (by intro; simp [strip]) rfl rfl
  apply (rail h j).same _ rfl rfl
  intro p
  exact ⟨Or.inl,fun q => q.resolve_right (fun u => y ⟨u.1,u.2.1⟩)⟩

theorem crossSlope {r t : Int} (a : Int) (h : 0≤t) (j : t<r) :
    Arc r blanks (axial r a t) (.port a (top t).swap) (.port a (far r t).swap) := by
  apply portArc
  exact (rail h j).transform Prod.swap Prod.swap (fun _ => rfl) (fun _ => rfl)
    (fun _ => Iff.rfl) (fun _ _ e => ⟨e.2,e.1⟩)

end Thin.Gem
