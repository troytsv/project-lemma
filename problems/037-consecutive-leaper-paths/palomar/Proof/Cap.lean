module

public import Proof.Routing

@[expose] public section
namespace Thin.Wide
namespace EvenCap

/- A turn runs from a low odd column to the low even column 2i,
   across the bar to 2i+2r+2, and on to the high odd column.
   Either outer leg can go by way of one extra even column. -/
inductive Edge (r l t : Int) : Int → Int → Int → Prop where
  | wrap : Edge r l t (2*r+1) r 0
  | lowA (i : Int) (a : 0<i) (b : i≤r) (c : 2*i-2*r-2 < -l) (d : 2*i≤r) :
      Edge r l t (2*i-1) (2*i+r) (2*i)
  | lowB (i : Int) (a : 0<i) (b : i≤r) (c : 2*i-2*r-2 < -l) (d : r<2*i) :
      Edge r l t (2*i-1) (2*i-r-1) (2*i)
  | lowIn (i : Int) (a : 0<i) (b : i≤r) (c : -l ≤ 2*i-2*r-2) :
      Edge r l t (2*i-1) (2*i-r-2) (2*i-2*r-2)
  | lowOut (i : Int) (a : 0<i) (b : i≤r) (c : -l ≤ 2*i-2*r-2) :
      Edge r l t (2*i-2*r-2) (2*i-r-1) (2*i)
  | bar (i : Int) (a : 0≤i) (b : i≤r) :
      Edge r l t (2*i) (2*i+r+1) (2*i+2*r+2)
  | highA (i : Int) (a : 0≤i) (b : i≤r) (c : t≤2*i) (d : 2*i+2≤r) :
      Edge r l t (2*i+2*r+2) (2*i+3*r+3) (2*i+2*r+3)
  | highB (i : Int) (a : 0≤i) (b : i≤r) (c : t≤2*i) (d : r<2*i+2) :
      Edge r l t (2*i+2*r+2) (2*i+r+2) (2*i+2*r+3)
  | highIn (i : Int) (a : 0≤i) (b : i≤r) (c : 2*i<t) :
      Edge r l t (2*i+2*r+2) (2*i+3*r+3) (2*i+4*r+4)
  | highOut (i : Int) (a : 0≤i) (b : i≤r) (c : 2*i<t) :
      Edge r l t (2*i+4*r+4) (2*i+3*r+4) (2*i+2*r+3)

variable {r l t : Int}

set_option maxHeartbeats 8000000 in
theorem compareEdges (hr : 3≤r) {x y z a b c : Int}
    (e : Edge r l t x y z) (f : Edge r l t a b c) :
    (y=b → x=a ∧ z=c) ∧ (x=a → y=b) ∧ (z=c → y=b) ∧ (x=c → x%2=0) := by
  cases e <;> cases f <;> omega

set_option maxHeartbeats 1000000 in
theorem slots (h : Size r l t) : Slots r l t (Edge r l t) (fun x => x%2=0) := by
  obtain ⟨hr,hl,hl',ht,ht'⟩ := h
  constructor
  · constructor
    · intro x y z e
      unfold inside leg
      cases e <;> omega
    intro x y z a b e f
    exact (compareEdges hr e f).1 rfl
  intro x y z a b c e f
  exact (compareEdges hr e f).2

/-- The data used from an outer leg, whether direct or subdivided. -/
structure LegData (R : Lines) (x z : Int) : Prop where
  src : ∃ y w, R x y w
  dst : ∃ w y, R w y z
  via : ∀ P, Along R P → (P x ↔ P z)

theorem direct {R : Lines} {x y z : Int} (e : R x y z) : LegData R x z :=
  ⟨⟨_,_,e⟩,⟨_,_,e⟩,fun _ p => p e⟩

theorem detour {R : Lines} {x y z v w : Int} (e : R x y z) (f : R z v w) :
    LegData R x w :=
  ⟨⟨_,_,e⟩,⟨_,_,f⟩,fun _ p => (p e).trans (p f)⟩

def foot (r i : Int) := if i=0 then 2*r+1 else 2*i-1

theorem low (i : Int) (a : 0≤i) (b : i≤r) :
    LegData (Edge r l t) (foot r i) (2*i) := by
  unfold foot
  split
  · subst i
    rw [show (2 : Int)*0=0 by omega]
    exact direct Edge.wrap
  have pos : 0<i := by omega
  by_cases c : -l ≤ 2*i-2*r-2
  · exact detour (Edge.lowIn i pos b c) (Edge.lowOut i pos b c)
  by_cases d : 2*i≤r
  · exact direct (Edge.lowA i pos b (by omega) d)
  exact direct (Edge.lowB i pos b (by omega) (by omega))

theorem high (i : Int) (a : 0≤i) (b : i≤r) :
    LegData (Edge r l t) (2*i+2*r+2) (2*i+2*r+3) := by
  by_cases c : 2*i<t
  · exact detour (Edge.highIn i a b c) (Edge.highOut i a b c)
  by_cases d : 2*i+2≤r
  · exact direct (Edge.highA i a b (by omega) d)
  exact direct (Edge.highB i a b (by omega) (by omega))

theorem ports (h : Size r l t) (x : Int) (hx : core r x) (px : x%2≠0) :
    Port (Edge r l t) x := by
  apply (slots h).port px
  unfold core at hx
  by_cases w : x=2*r+1
  · subst x
    exact ⟨_,pin.first Edge.wrap⟩
  by_cases u : x<2*r+1
  · obtain ⟨i,a,b,rfl⟩ : ∃ i : Int, 0<i ∧ i≤r ∧ x=2*i-1 :=
      ⟨(x+1)/2, by omega, by omega, by omega⟩
    have q := (low (l:=l) (t:=t) i (by omega) b).src
    rw [foot,ite_eq_right (by omega : i≠0)] at q
    obtain ⟨y,z,e⟩ := q
    exact ⟨_,pin.first e⟩
  obtain ⟨i,a,b,rfl⟩ : ∃ i : Int, 0≤i ∧ i≤r ∧ x=2*i+2*r+3 :=
    ⟨(x-1)/2-r-1, by omega, by omega, by omega⟩
  obtain ⟨u,y,e⟩ := (high (l:=l) (t:=t) i a b).dst
  exact ⟨_,pin.last e⟩

set_option maxHeartbeats 1000000 in
/-- Every even column is internal and is joined to an odd core column. -/
theorem cover (h : Size r l t) (x : Int) (hx : inside r l t x) (px : x%2=0) :
    Joint (Edge r l t) x ∧
    ∃ z, core r z ∧ z%2≠0 ∧ ∀ P, Along (Edge r l t) P → (P x ↔ P z) := by
  have s := slots h
  obtain ⟨hr,hl,hl',ht,ht'⟩ := h
  unfold inside at hx
  by_cases left : x<0
  · obtain ⟨i,a,b,c,rfl⟩ :
        ∃ i : Int, 0<i ∧ i≤r ∧ -l≤2*i-2*r-2 ∧ x=2*i-2*r-2 :=
      ⟨x/2+r+1, by omega, by omega, by omega, by omega⟩
    refine ⟨s.joint ⟨_,_,.lowOut i a b c⟩ ⟨_,_,.lowIn i a b c⟩,
      2*i-1, by unfold core; omega, by omega, ?_⟩
    exact fun _ p => (p (.lowIn i a b c)).symm
  by_cases lo : x<2*r+2
  · obtain ⟨i,a,b,rfl⟩ : ∃ i : Int, 0≤i ∧ i≤r ∧ x=2*i :=
      ⟨x/2, by omega, by omega, by omega⟩
    refine ⟨s.joint ⟨_,_,.bar i a b⟩ (low i a b).dst, foot r i, ?_, ?_, ?_⟩
    · unfold core foot
      split <;> omega
    · unfold foot
      split <;> omega
    exact fun P p => ((low i a b).via P p).symm
  by_cases hi : x<4*r+4
  · obtain ⟨i,a,b,rfl⟩ : ∃ i : Int, 0≤i ∧ i≤r ∧ x=2*i+2*r+2 :=
      ⟨x/2-r-1, by omega, by omega, by omega⟩
    exact ⟨s.joint (high i a b).src ⟨_,_,.bar i a b⟩, 2*i+2*r+3,
      by unfold core; omega, by omega, fun P p => (high i a b).via P p⟩
  obtain ⟨i,a,b,c,rfl⟩ :
      ∃ i : Int, 0≤i ∧ i≤r ∧ 2*i<t ∧ x=2*i+4*r+4 :=
    ⟨x/2-2*r-2, by omega, by omega, by omega, by omega⟩
  exact ⟨s.joint ⟨_,_,.highOut i a b c⟩ ⟨_,_,.highIn i a b c⟩, 2*i+2*r+3,
    by unfold core; omega, by omega, fun _ p => p (.highOut i a b c)⟩

theorem pairing (hr : 3≤r) (P : Int → Prop) (e : Along (Edge r l t) P) :
    Paired r (bank P (1-0)) := by
  have jump (i : Int) (a : 0≤i) (b : i≤r) : P (foot r i) ↔ P (2*i+2*r+3) :=
    ((low i a b).via P e).trans ((e (.bar i a b)).trans ((high i a b).via P e))
  constructor
  · intro i a b
    have j := jump (i+1) (by omega) (by omega)
    rw [show foot r (i+1) = 2*i+(1-0) by unfold foot; split <;> omega,
        show 2*(i+1)+2*r+3 = 2*(i+r+2)+(1-0) by omega] at j
    exact j
  have j := jump 0 (by omega) (by omega)
  rw [show foot r 0 = 2*r+(1-0) by unfold foot; split <;> omega,
      show 2*0+2*r+3 = 2*(r+1)+(1-0) by omega] at j
  exact j

end EvenCap

open EvenCap in
theorem cap_even {r l t : Int} (h : Size r l t) : ∃ R, Cap r l t 0 R := by
  have hr := h.step
  refine ⟨Edge r l t, (slots h).toSound, ?_, ports h, ?_, ?_, pairing hr, ?_⟩
  · exact fun x hx p => (cover h x hx p).1
  · intro x hx p y
    rintro ⟨a,b,q,e⟩
    unfold core at hx
    cases q <;> omega
  · intro x lo hi p
    obtain ⟨i,a,b,rfl⟩ : ∃ i : Int, 0≤i ∧ i≤r ∧ x=2*i :=
      ⟨x/2, by omega, by omega, by omega⟩
    exact ⟨pin.first (.bar i a b),pin.last (.bar i a b)⟩
  intro P e b f x hx p
  obtain ⟨z,hz,pz,q⟩ := (cover h x hx p).2
  exact (q P e).trans (f z hz pz)

end Thin.Wide
