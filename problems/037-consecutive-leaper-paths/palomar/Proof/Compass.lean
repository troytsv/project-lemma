module

public import Proof.Crown

@[expose] public section
namespace Thin.Crown
open ThinWrap
variable {h x y x' y' : Int} {c c' : Corner} {s s' : Bool} {A : Corner → Prop}
variable {p q : V}

theorem locate (h : Int) (c : Corner) (s : Bool) (p : V) : ∃ i j, p=atC h c s i j := by
  obtain ⟨k,w⟩ := p
  cases s
  · exact ⟨flip (2*h) c.1 k,flip (2*h) c.2 w,by simp [atC,flip];split <;> split <;> omega⟩
  exact ⟨flip (2*h) c.2 w,flip (2*h) c.1 k,by simp [atC,flip];split <;> split <;> omega⟩

theorem at_eq : atC h c s x y=atC h c s x' y' ↔ x=x' ∧ y=y' := by
  obtain ⟨a,b⟩ := c
  cases s <;> cases a <;> cases b <;> simp [atC,flip] <;> omega

theorem at_box : box h (atC h c s x y) ↔ 0≤x ∧ x≤2*h ∧ 0≤y ∧ y≤2*h ∧ (x+y)%2=1 := by
  obtain ⟨a,b⟩ := c
  cases s <;> cases a <;> cases b <;> simp [box,atC,flip] <;> omega

theorem at_deep : deep h (atC h c s x y) ↔
    2≤x ∧ x≤2*h-2 ∧ 2≤y ∧ y≤2*h-2 ∧ (x+y)%2=1 := by
  obtain ⟨a,b⟩ := c
  cases s <;> cases a <;> cases b <;> simp [deep,atC,flip] <;> omega

theorem at_diag : diag (atC h c s x y) (atC h c s x' y') ↔
    (x+1=x' ∨ x'+1=x) ∧ (y+1=y' ∨ y'+1=y) := by
  obtain ⟨a,b⟩ := c
  cases s <;> cases a <;> cases b <;> simp [diag,atC,flip] <;> omega

theorem at_swap (h : Int) (c : Corner) (s : Bool) (x y : Int) :
    atC h c (!s) x y=atC h c s y x := by cases s <;> rfl

theorem at_next (h : Int) (c : Corner) (s : Bool) (x y : Int) :
    inset (atC (h-2) c s x y)=atC h c s (x+2) (y+2) := by
  obtain ⟨a,b⟩ := c
  cases s <;> cases a <;> cases b <;> simp [inset,atC,flip] <;> omega

def side (h : Int) (z : Int) := z=0 ∨ z=2*h
def near (h : Int) (z : Int) := z=1 ∨ z=2*h-1
theorem end_sides (e : End h A p) :
    (side h p.1 ∧ near h p.2) ∨ (near h p.1 ∧ side h p.2) := by
  obtain ⟨⟨a,b⟩,s,_,rfl⟩ := e
  cases s <;> cases a <;> cases b <;> simp [side,near,atC,flip]

theorem noEnd (e : End h A (atC h c s x y)) :
    (side h x ∧ near h y) ∨ (near h x ∧ side h y) := by
  have u := end_sides e
  obtain ⟨a,b⟩ := c
  cases s <;> cases a <;> cases b <;> simp [side,near,atC,flip] at u ⊢ <;> omega

theorem deep_free (w : deep h p) : ¬ End h A p := by
  intro e
  have := end_sides e
  unfold deep at w
  unfold side near at this;omega

set_option maxHeartbeats 900000 in
theorem at_unique (g : 2≤h) (e : atC h c s 0 1 = atC h c' s' 0 1) : c=c' ∧ s=s' := by
  obtain ⟨a,b⟩ := c
  obtain ⟨d,f⟩ := c'
  cases s <;> cases s' <;> cases a <;> cases b <;> cases d <;> cases f <;>
    simp [atC,flip] at e ⊢ <;> omega

theorem spine (_g : 3≤h) (qv : box h q) (pin : deep h p)
    (z : diag q p) (out : ¬deep h q) :
    ∃ c s i j, q=atC h c s 1 j ∧ p=atC h c s 2 i ∧
      2≤j ∧ j≤h ∧ j%2=0 ∧ (i=j-1 ∨ i=j+1) ∧ 2≤i := by
  obtain ⟨a,b⟩ := q
  obtain ⟨u,v⟩ := p
  simp only [box,deep,diag] at qv pin z out
  rcases (show a=1 ∨ a=2*h-1 ∨ b=1 ∨ b=2*h-1 by omega) with e|e|e|e
  · by_cases k : b≤h
    · exact ⟨(false,false),false,v,b,by simp [atC,flip];omega,by simp [atC,flip];omega,by omega⟩
    exact ⟨(false,true),false,2*h-v,2*h-b,by simp [atC,flip];omega,by simp [atC,flip];omega,by omega⟩
  · by_cases k : b≤h
    · exact ⟨(true,false),false,v,b,by simp [atC,flip];omega,by simp [atC,flip];omega,by omega⟩
    exact ⟨(true,true),false,2*h-v,2*h-b,by simp [atC,flip];omega,by simp [atC,flip];omega,by omega⟩
  · by_cases k : a≤h
    · exact ⟨(false,false),true,u,a,by simp [atC,flip];omega,by simp [atC,flip];omega,by omega⟩
    exact ⟨(true,false),true,2*h-u,2*h-a,by simp [atC,flip];omega,by simp [atC,flip];omega,by omega⟩
  by_cases k : a≤h
  · exact ⟨(false,true),true,u,a,by simp [atC,flip];omega,by simp [atC,flip];omega,by omega⟩
  exact ⟨(true,true),true,2*h-u,2*h-a,by simp [atC,flip];omega,by simp [atC,flip];omega,by omega⟩

end Thin.Crown
