import CoastPassIslandTurn
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace Islands
variable {l u r' : Nat}

theorem Odd.evenY (sz : Bounds a c k n) (lift : NoX a c k n) (h : Odd a c k n P)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (l : 3*a+2<x) (u : x≤4*a)
    (e : pop (cut a c P x) (4*a+k+1) (5*a)%2=0) : ¬goodAt a c off P x := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  rintro ⟨p,g⟩
  have q:=h.q2 sz
  apply (recursion.mp g).2
  refine ⟨3*a+2,⟨q,by unfold D;omega⟩,?_⟩
  let T:=duo a c P x (3*a+2)
  have f := (h.take sz (by omega : 3*a+1<x)).take sz (by omega : 3*a+1<3*a+2)
  have par :=two (by omega) u (by omega) (by omega) p q (by omega) d c
  have top (z) (p : T z) (r : 4*a<z) : 4*a+k<z ∧ z<5*a := by
    have m:=h.cap _ p.1.1;unfold segment at m;have :=p.2;unfold D at this;omega
  change Loss a c off T
  by_cases v : ∃ z, T z ∧ 4*a<z
  · obtain ⟨z,b,t⟩:=v
    have m :=top z b t
    refine lift f.f f.q0 f.q1 (f.fill sz b (by omega) (by omega)) par top ?_ f.gap
    rw [popEq (Q:=cut a c P x)]
    · exact e
    intro z l u
    exact and_iff_left_of_imp (fun v=>by have :=h.floorY sz v.1 l u;unfold D;omega)
  refine bare sz f.f f.q0 (fun z p=>Nat.le_of_not_gt (fun r=>v ⟨z,p,r⟩)) (.inl f.q1) par ?_
  apply maxTwo (i:=x-3*a) (j:=x-3*a)
  intro z l u g;by_cases e : z=x-3*a
  · exact .inl e
  exact False.elim (g ⟨⟨h.mid sz _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)

theorem Odd.exchange (sz : Bounds a c k n) (lift : NoX a c k n) (h : Odd a c k n P)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (l : 4*a+2≤x) (u : x≤4*a+n) (p : P x)
    (b : 4*a+k+1≤y) (r : y<5*a) (q : P y) : Loss a c off (duo a c P x y) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  obtain ⟨keep,drop,_⟩:=upperPair (a:=a) (by omega) (by omega) (by omega) (by omega) p q (by omega) c
  obtain ⟨i,l',u',m⟩:=h.gap
  refine bothFree sz lift (CrestPass.kept sz.toSize h.f (by omega) (by omega))
    ((keep _ (by omega)).mpr h.q0) ((keep _ (by omega)).mpr h.q1)
    (fun _ t=>h.cap _ t.1.1) ?_ ?_ ?_ (fun z l u=>(keep _ (by omega)).mpr (h.mid sz z l u))
    ⟨i,l',u',fun t=>m t.1.1⟩
  · have e:=popDrop (Q:=duo a c P x y) l (by omega : x<4*a+n+1) p (by
      intro z l u;rw [drop _ (by omega)];exact and_congr_right fun _=>by omega)
    have :=h.left;omega
  · have e:=popDrop (Q:=duo a c P x y) b r q (by
      intro z l u;rw [drop _ (by omega)];exact and_congr_right fun _=>by omega)
    have :=h.right;omega
  rw [popEq (Q:=CrestPass.hole a P)]
  · exact d
  intro z l u;unfold CrestPass.hole;rw [keep _ (by omega)]

#print axioms Odd.evenY
#print axioms Odd.exchange
end Islands
end
end Screen.Coast.Narrow
