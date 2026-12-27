import NearLineMiddleProtectedHingeLight
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open LowC Guarded
theorem Light.pairC (s : Size a c) (u : Light a c r P) (l : 2*a+(c-2)≤x) (p : P x) :
    Answer a c (Pocket a c) (cut a c P x) := by
  have := s.width; have := s.offset; have := s.odd; have := s.even; have := u.le
  have e : (2*a+k a c)%2=(2*a+(c-2))%2 := by unfold k; omega
  obtain ⟨i,b,v,h,q,t,d⟩ := u.tail.mate p l (u.bound _ p) e
  unfold k at v
  let Q := duo a c P i (i+1)
  have w : Light a c r Q := by
    have m (z : Nat) (j : z<2*a+(c-2)) : Q z ↔ P z :=
      duoSame (by omega) (by omega) (by omega) (by omega)
    have n : above a Q=above a P := popEq (fun _ _ r => m _ (by omega))
    have c' : T a Q (c-2)=T a P (c-2) := popEq (fun _ _ r => m _ r)
    exact ⟨duoFrame u.toFrame (by omega) (by omega),u.pos,u.le,u.odd,fun _ j => (m _ (by omega)).mpr (u.before _ j),
      fun t => u.hole t.1.1,fun _ j => (m _ (by omega)).mpr (u.low _ j),
      (m _ (by omega)).mpr u.last,(m _ (by omega)).mpr u.prev,n.symm ▸ u.nb,
      c'.symm ▸ u.nc,(show U a Q (c-2)=U a P (c-2) from popEq (fun _ _ _=>m _ (by omega))).symm ▸ u.nu,u.tail.drop e (by
        intro z b r; unfold k at r; exact duoBefore (by omega) (by omega)) h,fun _ p=>u.bound _ p.1.1⟩
  rcases d with rfl|rfl
  · exact .inr ⟨_,survives t (by omega) (by omega),r,w⟩
  refine .inr ⟨_,survives q (by omega) (by omega),r,?_⟩
  change Light a c r (duo a c P (i+1) i)
  rw [swapped]; exact w

theorem Light.toNear (s : Size a c) (hh : HallLaw a c) (u : Light a c r P)
    (l : c-2≤i) (v : i<a) (p : P (a+i)) (t : T a (cut a c P (a+i)) a%2=1) :
    Loss a c off (duo a c P (a+i) (2*a)) := by
  have := s.width; have := s.offset
  have q : P (2*a) := u.before 0 u.pos
  have g := dPop (a:=a) (c:=c) (l:=2*a) (r:=2*a+a) (x:=2*a)
    (by omega) (by omega) (by omega) (survives (x:=a+i) (a:=a) (c:=c) q (by omega) (by omega))
  have n : above a (cut a c P (a+i))+1=above a P := dPop (by omega) (by omega) (by omega) p
  have n' : above a (duo a c P (a+i) (2*a))=above a (cut a c P (a+i)) := cPop (by omega) (by omega)
  have := u.nb
  refine hh.near (P:=duo a c P (a+i) (2*a)) (duoFrame u.toFrame (by omega) (by omega))
    (fun _ t => u.bound _ t.1.1)
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.low 0 (by omega)))
    (fun t => t.2 (.inl rfl)) (by omega) ?_
  unfold T at t ⊢; unfold duo; omega

theorem Light.split (s : Size a c) (u : Light a c r P)
    (l : c-2≤i) (v : i<a) (p : P (a+i))
    (t : T a (cut a c P (a+i)) a%2≠1) :
    Answer a c (Pocket a c) (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have := u.le
  have km : k a c=a+1-c := rfl
  have hi : i<k a c := by
    by_cases j : i<k a c
    · exact j
    have eq : T a (cut a c P (a+i)) a=T a P a := by
      apply popEq; intro z b _; exact ⟨And.left,fun pi => survives pi (by omega)
        (by have := u.bound _ pi; omega)⟩
    exact False.elim (t (by rw [eq,u.cTotal s]))
  have ct : T a (cut a c P (a+i)) a=T a P i := by
    unfold T; rw [Gap.add _ (j:=2*a+i) (by omega) (by omega),
      pop0 (l:=2*a+i) (by
        intro z b w q; have := u.bound z q.1;unfold cut D at q;omega), Nat.add_zero]
    exact cPop (by omega) (by omega)
  rw [ct] at t
  have tc := u.nc
  have pre (j : Nat) (b : c-2≤j) (e : j%2=0) (k' : j≤i) : T a P j%2=1 := by
    have d := (u.tail.sub (i:=2*a+(c-2)) (j:=2*a+j) (by omega) (by omega) rfl).even (by omega)
    unfold T at tc ⊢; rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega)]; omega
  have odd : i%2=1 := by
    by_cases d : i%2=0
    · exact False.elim (t (pre i l d (by omega)))
    omega
  have w : P (2*a+(i-1)) := by
    have tr := pre (i-1) (by omega) (by omega) (by omega)
    by_cases b : P (2*a+(i-1))
    · exact b
    unfold T at tr t
    rw [show 2*a+i=2*a+(i-1)+1 by omega,pop,bit0 b] at t
    split at t <;> omega
  have q := Hall.forced (i:=i-1) s u.toFrame w (by omega) (by omega) (by omega) (by omega)
  let Q := duo a c P (a+i) (a+(i-1))
  have m (z : Nat) (b : 2*a≤z) (e : z<2*a+k a c) : Q z ↔ P z ∧ z<2*a+(i-1) := by
    unfold Q; rw [duoEq]; apply and_congr_right; intro _; unfold D; omega
  have n : above a Q+2=above a P := duoCount p q (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) c
  have t' : T a Q (c-2)=T a P (c-2) := popEq (by
    intro z b e; rw [m z b (by omega)]; exact and_iff_left (by omega))
  have := u.nb
  have v' : Light a c r Q := by
    refine ⟨duoFrame u.toFrame (by omega) (by omega),u.pos,u.le,u.odd,?_,fun p => u.hole p.1.1,?_,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.last,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.prev,
      by omega,t'.symm ▸ u.nc,(show U a Q (c-2)=U a P (c-2) from popEq (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))).symm ▸ u.nu,u.tail.restrict (by omega) (fun z b e => m _ (by omega) e) (by omega),fun _ p=>u.bound _ p.1.1⟩
    · intro j v; exact (m _ (by omega) (by omega)).mpr ⟨u.before _ v,by omega⟩
    intro j v; exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.low _ v)
  exact returnB s q v (by omega) (by omega) ⟨r,v'⟩

end
end NearPass.Hinge
