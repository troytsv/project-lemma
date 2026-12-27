import DuoPassFilmSeed
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle


structure Home (a c k m i : Nat) (P : Board) : Prop where
  f : Room a c (4*a) P
  a0 : ¬P (4*a)
  il : 4≤i
  iu : i+2≤m
  ie : i%2=0
  head : ∀ z,4*a<z → z<4*a+i → P z
  miss : ¬P (4*a+i)
  fill : ∀ z,4*a+k<z → z≤4*a+k+i+1 → P z
  cap : ∀ z,P z→z<5*a
  parity : pop P (4*a+1) (5*a)%2=1

theorem toHome (s : Bounds a c k m)
    (g : ∀ {P : Board} {i : Nat}, Home a c k m i P → Loss a c off P) : HomeLaw a c k m := by
  intro i t P h
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  have :=h.il;have :=h.iu;have :=h.ie;have :=h.it;have :=h.lo;have :=h.hi
  let R:=duo a c P (4*a) (5*a+k+t)
  have kept (z) (l : 4*a<z) (u : z<5*a) : R z ↔ P z :=
    ⟨fun p=>p.1.1,fun p=>⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine ⟨h.f.haveAt _ (by omega) (by omega),⟨h.anchor,by unfold D;omega⟩,?_⟩
  have f:Room a c (4*a) R :=
    ⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
      fun _ l u=>⟨⟨h.f.haveAt _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩⟩
  have cap (z) (p:R z) : z<5*a:=by
    have :=h.top z p.1.1;have :=p.1.2;have :=p.2;unfold D at *;omega
  have e:pop R (4*a+1) (5*a)%2=1:=by
    rw [popEq (Q:=P) (by intro z l u;exact kept _ (by omega) u)];exact h.parity
  by_cases li : 4≤i
  · exact g (i:=i) ⟨f,fun p=>p.1.2 (.inl rfl),li,h.iu,h.ie,
      fun _ l u=>(kept _ l (by omega)).mpr (h.head _ l u),fun p=>h.miss p.1.1,
      fun _ l u=>(kept _ (by omega) (by omega)).mpr (h.belt _ (by omega) (by omega)),cap,e⟩
  have b:i=2:=by omega
  have tip : R (4*a+1) := (kept _ (by omega) (by omega)).mpr h.first
  have off2 : ¬R (4*a+2):= by rw [←b];exact fun p=>h.miss p.1.1
  refine FifthHigh.oneLoss (P:=R) s.toSize s.e s.l s.w
    (FifthHigh.one s (FifthHigh.leaves s)) ⟨f,cap,?_,?_⟩
    (.inl ((kept _ (by omega) (by omega)).mpr (h.belt _ (by omega) (by omega))))
  · intro z u
    exact ⟨fun p=>by
      have v:=p.1.2;unfold D at v
      apply Classical.byContradiction;intro e
      exact off2 (by rw [show 4*a+2=4*a+z by omega];exact p),fun e=>by subst z;exact tip⟩
  rw [Rim.popAdd R (j:=4*a+3) (by omega) (by omega),
    popSingle (x:=4*a+1) (by omega) (by omega) tip (by
      intro z l u p;apply Classical.byContradiction;intro b
      exact off2 (by rw [show 4*a+2=z by omega];exact p))] at e
  omega
#print axioms toHome
end
end Screen.DuoPass.Film
