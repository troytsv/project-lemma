import GapPassWindPlay
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

open CrestPass

open DuoPass.FifthHigh
namespace Wind
variable {h v b d : Nat}

open Dawn

theorem north (s:Bounds a c k n) (p:Rail a c k P)
    (q:Late a (k+i) P) (l:1≤i) (u:i≤n) (z:i%2=1 ∨ i=2) (e:ys a k P%2=0) :
    Answer a c P (3*a+1) (3*a-1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let T:=duo a c P (3*a+1) (3*a-1)
  have hi (j) (b:1≤j) (w:j≤n) : T (3*a+k+j) ↔ j≠i ∧ j<n := by
    unfold T duo cut D;rw [Nat.add_assoc (3*a) k,q _ (by omega) (by omega)];omega
  have bound (x) (r:P x) (b:4*a+k<x) (w:x<5*a) : 4*a+k+4≤x ∧ x<4*a+k+i:=by
    have ne:¬D a c (3*a+3) x:=fun d=>((q 3 (by omega) (by omega)).mp
      (p.f.toReady.down s.toSize (by omega) r d)).1 rfl
    have ni:¬D a c (3*a+(k+i)) x:=fun d=>((q _ (by omega) (by omega)).mp
      (p.f.toReady.down s.toSize (by omega) r d)).2 rfl
    unfold D at ne ni;omega
  refine ⟨p.q1,⟨p.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,
    State.loss s (h:=i) (r:=n-1) (P:=T)
    ⟨(p.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),by omega,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x b v;unfold T duo cut D;rw [and_iff_right (p.f.haveAt _ b v)];omega
  · intro j v
    by_cases g:j=0
    · subst j;exact iff_of_true ⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩ (by omega)
    unfold T duo cut D;rw [q _ (by omega) (by omega)];omega
  · intro j l v;rw [hi _ l (by omega)];omega
  · intro j l v;rw [hi _ (by omega) v];omega
  · intro h j b v o;rw [hi _ (by omega) (by omega),hi _ (by omega) (by omega)];omega
  · exact fun _=>⟨rfl,fun j l v=>(hi _ (by omega) (by omega)).mpr (by omega)⟩
  · intro x v d
    rcases p.top x v.1.1 d with rfl|t
    · exact False.elim (v.1.2 (by unfold D;omega))
    exact bound _ v.1.1 t.1 t.2
  unfold ys
  rw [popEq (Q:=P) (by intro x l v;exact ⟨fun r=>r.1.1,fun t=>by
    have :=bound x t (by omega) v;exact ⟨⟨t,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
  exact e

theorem odd (s:Bounds a c k n) (p:Band a c k (k+i) 3 P)
    (l:1≤i) (u:i≤n) (z:i%2=1 ∨ i=2) (e:ys a k P%2=0) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  refine rise3 (I:=Late a (k+i)) s (evenTop s) (closeBoth s).1 (closeBoth s).2 p.toRail p.hsOdd
    (fun j l u=>(p.low _ (by omega) (by omega)).mpr (by omega))
    (fun v=>((p.low _ (by omega) (by omega)).mp v).1 rfl) e p.low ?_
    (fun _ h v w=>(north s h v l u z w).reject) (fun _ v=>(v _ (by omega) (by omega)).mpr (by omega))
  intro P Q v sub ke j l u
  rw [←v _ l u]
  exact ⟨sub _,ke _ (by omega)⟩

#print axioms north
#print axioms odd
end Wind
end
end Screen.Coast.GapPass
