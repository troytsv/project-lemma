import CoastPassLedgePlace
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Ledge
open Narrow Strand


variable (s:Bounds a c k n) (h:Frame a c k n r i P)
include s h

theorem Frame.onPin (v:P (4*a+r)) : ¬Loss a c off (cut a c P (3*a+r)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have idx:=h.idx
  have h':=h.top _ v
  have m:=h.edge (by omega)
  have q₂:=(h.pair 1 (by omega) (by omega) (.inl (by omega))).mp h.q
  have z:= (Gap.physicalD s.region).mp (show D a c (3*a+(n-2)) (4*a+r) by unfold D;omega)
  have g:= h.f.ok.2 _ v _ (prepared s _ (by omega)) z.1 z.2
  let R:=duo a c P (3*a+r) (3*a+1)
  have eq (j) (l:j≤4*a) : R j ↔ P j ∧ j≠3*a+r ∧ j≠3*a+1 := by
    simp only [R,duo,cut,D,and_assoc];exact and_congr_right fun _=>by omega
  intro p;apply (recursion.mp p).2
  refine ⟨_,⟨h.q,by unfold D;omega⟩,stop (P:=R) s
    (CrestPass.kept s.toSize h.f (by omega) (by omega))
    ((eq _ (by omega)).mpr ⟨h.q0,by omega,by omega⟩)
    (fun q=>q.2 (.inl rfl)) ?_ ?_ (fun q=>h.last q.1.1) ?_
    idx.1 idx.2.1 idx.2.2.1 ?_ (.inr ⟨(eq _ (by omega)).mpr ⟨q₂,by omega,by omega⟩,
      by omega,fun q=>q.1.2 (.inl rfl),(eq _ (by omega)).mpr ⟨g,by omega,by omega⟩,
      (eq _ (by omega)).mpr ⟨m,by omega,by omega⟩⟩)⟩
  · intro z p
    have :=h.top _ p.1.1;have :=p.2;unfold D at this;omega
  · intro z l u;exact (eq _ (by omega)).mpr ⟨h.mid _ l u,by omega,by omega⟩
  · rw [eq _ (by omega),eq _ (by omega),and_iff_left (by omega),and_iff_left (by omega)];exact h.tip
  intro j l u g
  rw [eq _ (by omega),eq _ (by omega),h.pair _ (by omega) u g]
  unfold start at g;exact and_congr_right fun _=>by omega

theorem Frame.onQ (l:3*a<x) (u:x≤3*a+n) (ne:x≠3*a+r) (p:P x) :
    ∃ y, cut a c P x y ∧
      (Loss a c off (duo a c P x y) ∨ Frame a c k n r i (duo a c P x y)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have idx:=h.idx
  have vn:x≠3*a+n := fun e=>h.last (e ▸ p)
  obtain ⟨j,y,m,w,o,q,e⟩:∃ j y, 1≤j ∧ j<n-1 ∧ start r j ∧ P y ∧
      (x=3*a+j ∧ y=3*a+(j+1) ∨ y=3*a+j ∧ x=3*a+(j+1)) := by
    obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
    by_cases b:start r z
    · have u:z<n-1:=by unfold start at b;omega
      exact ⟨z,_,by omega,u,b,(h.pair _ (by omega) u b).mp p,.inl ⟨rfl,rfl⟩⟩
    have o:start r (z-1):=by unfold start at *;omega
    unfold start at b
    exact ⟨z-1,_,by omega,by omega,o,(h.pair _ (by omega) (by omega) o).mpr
      (by rwa [show z-1+1=z by omega]),.inr ⟨rfl,by omega⟩⟩
  let R:=duo a c P x y
  have eq (z) (l:z≤4*a) : R z ↔ P z ∧ z≠3*a+j ∧ z≠3*a+(j+1) := by
    simp only [R,duo,cut,D,and_assoc];exact and_congr_right fun _=>by omega
  have eq' (z) (l:1≤z) (u:z<n) : R (4*a+z) ↔ P (4*a+z) ∧ z<j := by
    simp only [R,duo,cut,D,and_assoc];exact and_congr_right fun _=>by omega
  have f : Room a c (3*a) R :=CrestPass.kept s.toSize h.f (by omega) (by omega)
  have q0 :=(eq _ (by omega)).mpr ⟨h.q0,by omega,by omega⟩
  have mid (z) (l:n<z) (u:z<k+n) :=(eq _ (by omega)).mpr ⟨h.mid _ l u,by omega,by omega⟩
  have last:¬R (3*a+n):=fun g=>h.last g.1.1
  have tip:R (4*a) ↔ ¬R (3*a+(k+n)) :=by
    rw [eq _ (by omega),eq _ (by omega),and_iff_left (by omega),and_iff_left (by omega)];exact h.tip
  have pair (z) (l:1≤z) (u:z<n-1) (g:start r z) : R (3*a+z) ↔ R (3*a+(z+1)) := by
    rw [eq _ (by omega),eq _ (by omega),h.pair _ l u g]
    unfold start at g o;exact and_congr_right fun _=>by omega
  unfold start at o
  have pin:=(eq _ (by omega)).mpr ⟨h.pin,by omega,by omega⟩
  refine ⟨_,⟨q,by unfold D;omega⟩,?_⟩
  by_cases rj:j=1
  · left
    refine stop (P:=R) s f q0 ?_ ?_ mid last tip idx.1 idx.2.1 idx.2.2.1
      (fun _ l=>pair _ (by omega)) (.inl ⟨?_,pin⟩)
    · rw [eq _ (by omega)];omega
    · intro z g;have :=h.top _ g.1.1;have :=g.1.2;have w:=g.2;unfold D at this w;omega
    rw [eq _ (by omega)];omega
  right
  refine ⟨⟨idx,fun _ p=>h.top _ p.1.1,?_⟩, f,q0,(eq _ (by omega)).mpr ⟨h.q,by omega,by omega⟩,
    Narrow.two l (by omega) (by omega) (by omega) p q (by omega) h.d c,mid,last,tip,pin,
    fun b=>(eq _ (by omega)).mpr ⟨h.edge b,by omega,by omega⟩,pair⟩
  intro z t g;have :=g.clean s.e idx
  change R (4*a+z) ↔ R (4*a+t)
  rw [eq' _ (by omega) (by omega),eq' _ (by omega) (by omega),h.xp _ _ g]
  unfold bond start at g;exact and_congr_right fun _=>by omega

#print axioms Frame.onPin
#print axioms Frame.onQ
end Ledge
end
end Screen.Coast
