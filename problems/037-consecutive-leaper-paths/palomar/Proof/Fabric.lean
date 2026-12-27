module

public import Proof.Routing
public import Proof.Alternating

@[expose] public section
namespace Thin.Wide
open Site

/-- Signed local coordinates are shifted by l before reading squares.
    The colour a is the physical colour after that shift. -/
def lineParity (a : Nat) (l : Int) (i : Nat) : Int := (a+l+i)%2

structure Fabric (r n a : Nat) (l t : Int) where
  dim : Size r l t
  length : (n:Int)=4*r+4+l+t
  tone : a<2
  R : Nat → Lines
  top : Cap r l t (lineParity a l 0) (R 0)
  bot : Cap r l t (lineParity a l r) (R (r-1))
  join : Hub r l t (R 1)
  middle : ∀ k : Nat, 2≤k → k+1<r → Plain r l t (lineParity a l (k+1)) (R k)

variable {r n a : Nat} {l t : Int}
namespace Fabric
variable (F : Fabric r n a l t)

include F in
theorem large : 3≤r := by have := F.dim.step; omega

theorem sound {k : Nat} (b : k<r) : Sound r l t (F.R k) := by
  by_cases e : k=0
  · exact e.symm ▸ F.top.toSound
  by_cases f : k=1
  · exact f.symm ▸ F.join.toSound
  by_cases g : k=r-1
  · exact g.symm ▸ F.bot.toSound
  exact (F.middle k (by omega) (by omega)).toSound

def node : Site → Prop
  | mark i x => i≤r ∧ x<n ∧ (i+x)%2=a
  | aux k y => k<r ∧ used (F.R k) ((y:Int)-l)

def edge : Site → Site → Prop
  | mark i x, aux k y
  | aux k y, mark i x =>
    k<r ∧ k≤i ∧ i≤k+1 ∧ (i+x)%2=a ∧ pin (F.R k) ((x:Int)-l) ((y:Int)-l)
  | _,_ => False

theorem symmetric {u v} (e : F.edge u v) : F.edge v u := by
  cases u <;> cases v <;> exact e

theorem fits {u} (m : F.node u) : Fits a 0 n r u := by
  cases u with
  | mark i x => exact ⟨m.1,Nat.zero_le _,m.2⟩
  | aux k y =>
    obtain ⟨h,x,z,g⟩ := m
    have q := (F.sound h |>.legal g).2.1
    have := F.length
    unfold inside at q
    exact ⟨h,Nat.zero_le _,by omega⟩

theorem left {u v} (e : F.edge u v) : F.node u := by
  cases u <;> cases v
  · exact False.elim e
  · obtain ⟨h,_,ki,p,s⟩ := e
    have hx := (s.label (F.sound h)).1
    have := F.length
    unfold inside at hx
    exact ⟨by omega,by omega,p⟩
  · obtain ⟨h,_,_,_,x,z,g,_⟩ := e
    exact ⟨h,x,z,g⟩
  exact False.elim e

theorem legal {u v} (e : F.edge u v) : Near r u v := by
  cases u <;> cases v
  · exact False.elim e
  · obtain ⟨h,b,c,_,s⟩ := e
    have d := (s.label (F.sound h)).2.2
    exact ⟨b,c,by unfold Reach; unfold leg at d; omega⟩
  · obtain ⟨h,b,c,_,s⟩ := e
    have d := (s.label (F.sound h)).2.2
    exact ⟨b,c,by unfold Reach; unfold leg at d; omega⟩
  exact False.elim e

/-- Unique mark at local column x in the band of layer k. -/
def row (a : Nat) (l : Int) (k : Nat) (x : Int) : Nat :=
  k+((a+l+k+x)%2).toNat

def tileMark (a : Nat) (l : Int) (k : Nat) (x : Int) : Site :=
  mark (row a l k x) (x+l).toNat

theorem place {i k : Nat} {x : Int}
    (b : k≤i) (c : i≤k+1) (e : x%2=lineParity a l i) :
    tileMark a l k x = mark i (x+l).toNat := by
  unfold tileMark row
  unfold lineParity at e
  exact congrArg (fun j => mark j (x+l).toNat) (by omega)

theorem pin_edge {k : Nat} {x y : Int} (b : k<r) (p : pin (F.R k) x y) :
    F.edge (tileMark a l k x) (aux k (y+l).toNat) := by
  obtain ⟨hx,hy,_⟩ := p.label (F.sound b)
  have ha := F.tone
  unfold inside at hx hy
  simp only [tileMark,row,edge]
  refine ⟨b,by omega,by omega,by omega,?_⟩
  rwa [show (((x+l).toNat:Int)-l)=x by omega,show (((y+l).toNat:Int)-l)=y by omega]

theorem auxiliary {k y : Nat} (m : F.node (aux k y)) :
    ∃ v w, v≠w ∧ ∀ u, F.edge (aux k y) u ↔ u=v ∨ u=w := by
  obtain ⟨b,x,z,e⟩ := m
  have H := F.sound b
  obtain ⟨hx,_,hz,xz,_⟩ := H.legal e
  have av := F.pin_edge b (pin.first e)
  have bv := F.pin_edge b (pin.last e)
  rw [show (((y:Int)-l+l).toNat)=y by omega] at av bv
  refine ⟨tileMark a l k x,tileMark a l k z,?_,fun u => ⟨?_,fun h => ?_⟩⟩
  case refine_3 =>
    rcases h with rfl|rfl
    · exact F.symmetric av
    exact F.symmetric bv
  · unfold inside at hx hz
    intro he
    have ec := (mark.inj he).2
    omega
  cases u with
  | aux => exact False.elim
  | mark i q =>
    rintro ⟨_,ik,ki,p,d⟩
    have a0 : tileMark a l k ((q:Int)-l)=mark i q := by
      simp only [tileMark,row,mark.injEq]
      omega
    rw [← a0]
    exact ((pin.ends H e).mp d).imp (congrArg _) (congrArg _)

end Fabric
end Thin.Wide
