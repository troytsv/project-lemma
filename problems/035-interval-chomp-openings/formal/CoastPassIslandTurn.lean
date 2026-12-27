import CoastPassIslandPlay
import ZeroPassStrike
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace Islands
variable {l u r' : Nat}

def edge (a k n : Nat) (P : Board) :=
    (P (4*a) ↔ P (3*a+k+n)) ∨ ∀ t,1≤t → t≤n → P (3*a+(k+t))

theorem Odd.first (sz : Bounds a c k n) (h : Odd a c k n P)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (r : edge a k n P) : ¬goodAt a c off P (3*a+1) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  rintro ⟨p,w⟩
  have f : Room a c (3*a) (cut a c P (3*a+1)) :=
    ⟨h.f.toReady.keep sz.toSize (by omega),fun _ l u=>⟨h.f.haveAt _ l u,by unfold D;omega⟩⟩
  have cap (t) (q : cut a c P (3*a+1) t) : t≤4*a ∨ 4*a+k<t ∧ t<5*a := by
    have m :=h.cap _ q.1;unfold segment at m;have :=q.2;unfold D at this;omega
  by_cases m : P (4*a) ↔ P (3*a+k+n)
  · apply (recursion.mp w).2
    have z:=h.mid sz (n+1) (by omega) (by omega)
    refine ⟨3*a+(n+1),⟨z,by unfold D;omega⟩,?_⟩
    refine bare sz (CrestPass.kept sz.toSize h.f (by omega) (by omega))
      ⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩ ?_ (.inr ?_)
      (two (by omega) (by omega) (by omega) (by omega) p z (by omega) d c) ?_
    · intro t g;have :=cap t g.1;have v:=g.2;unfold D at v;omega
    · exact ⟨fun t=>⟨⟨m.mp t.1.1,by unfold D;omega⟩,by unfold D;omega⟩,
        fun t=>⟨⟨m.mpr t.1.1,by unfold D;omega⟩,by unfold D;omega⟩⟩
    apply maxTwo (i:=n+1) (j:=n+1);intro z l u g
    by_cases e : z=n+1
    · exact .inl e
    exact False.elim (g ⟨⟨h.mid sz _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)
  have full:=r.resolve_left m
  have a0 : ¬P (4*a) := fun t=>m (iff_of_true t (by rw [Nat.add_assoc];exact full n (by omega) (by omega)))
  obtain ⟨i,l,u,g⟩:=h.gap
  refine Screen.DuoPass.FifthHigh.strikeFull sz f ⟨h.q0,by unfold D;omega⟩
    (fun t=>t.2 (.inl rfl))
    (fun j l u=>⟨h.mid sz j l u,by unfold D;omega⟩) ?_ ?_
    (fun t l u=>⟨full _ l u,by unfold D;omega⟩) ⟨i,l,u,fun r=>g r.1⟩ w
  · intro t q b
    exact (cap t q).resolve_left (fun z=>a0 ((show t=4*a by omega) ▸ q.1))
  rw [←toggle (by omega) (by omega) p c];omega

theorem Odd.evenX (sz : Bounds a c k n) (h : Odd a c k n P)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (l : 3*a+1<x) (u : x≤4*a)
    (e : pop (cut a c P x) (4*a+2) (4*a+n+1)%2=0) : ¬goodAt a c off P x := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  have b : x≤3*a+n := by
    apply Nat.le_of_not_gt;intro w
    rw [popEq (Q:=P) (by intro z l u;exact and_iff_left (by unfold D;omega))] at e
    have :=h.left;omega
  rintro ⟨p,g⟩
  have q:=h.mid sz (n+1) (by omega) (by omega)
  apply (recursion.mp g).2
  refine ⟨3*a+(n+1),⟨q,by unfold D;omega⟩,?_⟩
  refine xEven sz (CrestPass.kept sz.toSize h.f (by omega) (by omega))
    ⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨h.q1,by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_
    (two (by omega) u (by omega) (by omega) p q (by omega) d c) ?_
  · intro z p;have m:=h.cap _ p.1.1;unfold segment at m;have :=p.2;unfold D at this;omega
  · rw [popEq (Q:=cut a c P x) (by intro z l u;exact and_iff_left (by unfold D;omega))];exact e
  apply maxTwo (i:=n+1) (j:=n+1)
  intro z l u g;by_cases v : z=n+1
  · exact .inl v
  exact False.elim (g ⟨⟨h.mid sz _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)

#print axioms Odd.first
#print axioms Odd.evenX
end Islands
end
end Screen.Coast.Narrow
