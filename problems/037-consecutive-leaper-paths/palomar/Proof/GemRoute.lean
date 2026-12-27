module

public import Proof.CloseGem
public import Proof.SwitchLaw
public import Proof.Coordinates

@[expose] public section
namespace Thin.Gem
open ThinWrap

variable {r : Int} {S : Wing} {s t : Node} {T : Trace Node}

def Route (r : Int) (Q : Trace V) :=
  (∀ ⦃p⦄, Q.Has p → within r p) ∧ (∀ ⦃p q⦄, Q.Step p q → hop r p q)

theorem okNodes (d : Follows r (matrix r) S s t T) (sub : ∀ a p, S a p → panels r a p)
    {x : Node} (u : T.Has x) : allowed r x := by
  cases x with
  | base p => exact (d.bases p).mp u
  | via p => exact (d.joins p).mp u
  | port a p => exact sub a p ((d.sides a p).mp u)

def Rich (r : Int) (Q : Trace V) :=
  ∀ p, usable r p → Q.Has (stair r p) ∧ ¬Q.Has (spare r p)

theorem mapped (hr : 3≤r) (d : Follows r (matrix r) S s t T) (sub : ∀ a p, S a p → panels r a p) :
    ∃ Q : Trace V, Q.n=T.n ∧ Route r Q ∧ Q.first=address r s ∧ Q.last=address r t ∧
      (∀ p, Q.Has p → p.1≤2*r ∨ medial r p.2) ∧ Rich r Q := by
  have h := @okNodes r S s t T d sub
  let Q := T.map (address r) (fun x y a b => addr_inj hr (h a) (h b))
  refine ⟨Q,rfl,⟨?_,?_⟩,congrArg (address r) d.src,congrArg (address r) d.dst,?_,?_⟩
  · intro p a
    obtain ⟨x,b,rfl⟩ := Trace.map_has.mp a
    exact (addr_ok hr (h b)).1
  · rintro x y ⟨i,j,a,b,p,rfl,rfl⟩
    exact addr_hop hr (h (x:=T.f i) ⟨i,a,rfl⟩) (h (x:=T.f j) ⟨j,b,rfl⟩)
      (d.moves ⟨i,j,a,b,p,rfl,rfl⟩)
  · intro p a
    obtain ⟨x,b,rfl⟩ := Trace.map_has.mp a
    exact (addr_ok hr (h b)).2
  intro p u
  refine ⟨Trace.map_has.mpr ⟨.via p,(d.joins _).mpr u.1,rfl⟩,?_⟩
  intro v
  obtain ⟨x,b,e⟩ := Trace.map_has.mp v
  have j := (addr_ok hr (h b)).2
  rw [e] at j
  exact (spare_ok hr u.1).2 j

theorem Route.attach {P Q : Trace V} (p : Route r P) (q : Route r Q) (d : P.Apart Q)
    (j : hop r P.last Q.first) : Route r (P.cat Q d) := by
  constructor
  · intro x u
    exact ((Trace.cat_has d).mp u).elim (fun a => p.1 a) (fun a => q.1 a)
  intro x y v
  rcases (Trace.cat_step d).mp v with u|u|u
  · exact p.2 u
  · exact q.2 u
  rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact j
  exact j.flip

theorem singleton {x : V} (e : within r x) : Route r (Trace.one x) := by
  exact ⟨fun _ p => (Trace.one_has.mp p).symm ▸ e,fun _ _ p => False.elim (Trace.one_no_step p)⟩

/-- Both tips are in the unused high-row part of the corners. -/
theorem attachTips (hr : 3≤r) {z : Int} (cond : z=if r%2=0 then 0 else r)
    (d : Follows r (matrix r) (panels r) (.base (r,z)) (.base (0,r)) T) :
    ∃ Q : Trace V, Q.n=T.n+2 ∧ Route r Q ∧
      Q.first=tipA r ∧ Q.last=tipB r ∧ Rich r Q := by
  obtain ⟨P,n,w,first,last,left,rich⟩ := mapped hr d (fun _ _ e => e)
  let a : V := (3*r,if z=0 then 2*r+1 else r-1)
  let b : V := (2*r+1,3*r)
  have ida : a=tipA r := by
    have bit : z=0 ↔ r%2=0 := by split at cond <;> omega
    simp only [a,tipA,bit]
  have x : within r a := by simp only [within,a]; split <;> omega
  have y : within r b := by simp only [within,b]; omega
  have j : hop r a P.first := by
    rw [first]
    simp only [hop,address,centre,a,gap]
    split at cond <;> split <;> omega
  have k : hop r P.last b := by
    rw [last]
    simp only [hop,address,centre,b,gap]
    omega
  have l : (Trace.one a).Apart P := by
    intro u h t
    obtain rfl : u=a := Trace.one_has.mp h
    have := left _ t
    simp only [a,medial] at this
    split at this <;> omega
  have v : ((Trace.one a).cat P l).Apart (Trace.one b) := by
    intro u h t
    obtain rfl : u=b := Trace.one_has.mp t
    rcases (Trace.cat_has l).mp h with h|h
    · have g := congrArg Prod.fst (Trace.one_has.mp h)
      simp only [a,b] at g; omega
    have := left _ h
    simp only [b,medial] at this;omega
  have u := (singleton x).attach w l j
  have finish := u.attach (singleton y) v (by rw [Trace.cat_last]; exact k)
  refine ⟨_,?_,finish,?_,?_,?_⟩
  · change 1+P.n+1=T.n+2;omega
  · rw [Trace.cat_first,Trace.cat_first]; exact ida
  · rw [Trace.cat_last]; rfl
  intro p hp
  rw [Trace.cat_has,Trace.cat_has,Trace.cat_has,Trace.cat_has,
    Trace.one_has,Trace.one_has,Trace.one_has,Trace.one_has]
  obtain ⟨j,g⟩ := rich p hp
  refine ⟨.inl (.inr j),?_⟩
  rintro ((e|e)|e)
  · exact hp.2.1 (e.trans ida)
  · exact g e
  exact hp.2.2 e

theorem mappedCycle (hr : 3≤r) (d : Follows r (matrix r) S s t T)
    (sub : ∀ a p, S a p → panels r a p) (c : link r t s) :
    ∃ Q : Trace V, Q.n=T.n ∧ Route r Q ∧ hop r Q.last Q.first ∧ Rich r Q := by
  obtain ⟨Q,n,q,f,g,_,rich⟩ := mapped hr d sub
  have x := okNodes d sub T.begin_mem
  have y := okNodes d sub T.end_mem
  rw [d.src] at x
  rw [d.dst] at y
  exact ⟨Q,n,q,by rw [g,f];exact addr_hop hr y x c,rich⟩

end Thin.Gem
