import NearLineMiddlePassFlexBad
import NearLineMiddlePassFlexZeroSpec
import NearLineMiddleFlexCJoin
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n w : Nat} {P Q R : Board}
set_option maxHeartbeats 1900000
namespace Tall
open Anchor.Reserve Switch
variable {u v q d : Nat}

theorem runCount (r : Trace P x y d) : pop P x y%2=0 := by
  induction r with
  | empty => rw [pop0 (by intros;omega)]
  | skip t p ih =>
    have :=t.lower
    rw [pop,ite_eq_left (by omega),bit0 p];omega
  | take t _ _ _ p q ih =>
    have :=t.lower
    rw [pop,ite_eq_left (by omega),pop,ite_eq_left (by omega),bit1 p,bit1 q];omega

theorem boundary (r : Trace P x y d) (l : x≤z) (h : z<y) (b : ¬P z) :
    pop P x z%2=0 := by
  rcases r.trim l (by omega) with m | ⟨_,_,_,_,_,_,_,p⟩
  · exact runCount m
  exact False.elim (b p)

theorem head (r : Trace P x y d) (l : x<y) (p : P x) : P (x+1) := by
  obtain ⟨j,b,v,m,n,g,_⟩:=r.partner (Nat.le_refl _) l p
  rwa [show x=j by omega]

theorem finalOdd (s : Size a c) (g : End3 a c P) : weight a c P%2=1 ∧ ¬Bad a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  obtain ⟨u,l,h,p,t,m⟩:=g
  have r := runCount t
  have cnt : pop P (3*a) (3*a+(c-2))%2=1 := by
    rw [Gap.add _ (j:=3*a+u) (by omega) (by omega),
      popSingle (l:=3*a+u) (by omega) (by omega) p (by
        intro z d v p;exact Classical.byContradiction fun n=>m z (by omega) v p)]
    omega
  refine ⟨cnt,?_⟩
  rintro ⟨q,v,b,o,j,h,e,cnt',w⟩
  have z : pop P (3*a+q) (3*a+(v-1))%2=1 ∧ ¬P (3*a+(v-1)) := by
    rcases w with w|⟨r,w⟩
    · refine ⟨?_,by rw [w _ (by omega) (by omega)];omega⟩
      rw [Gap.add _ (j:=3*a+q+1) (by omega) (by omega),
        pop0 (by intro z l r;rw [w _ l (by omega)];omega),
        popfull (by intro z l r;rw [w _ (by omega) (by omega)];omega)]
      omega
    refine ⟨?_,by rw [w _ (by omega) (by omega)];omega⟩
    rw [popSingle (x:=3*a+q) (by omega) (by omega) ((w _ (by omega) (by omega)).mpr rfl)
      (by intro z l r d;exact (w _ l (by omega)).mp d)]
  have :=boundary t (by omega) (by omega) z.2
  rw [Gap.add _ (j:=3*a+q) (by omega) (by omega)] at this cnt
  omega

theorem reroute (r : Trace P x y d) (j : x<z) (l : z<y) (o : (z-x)%2=1)
    (full : ∀ i,x≤i → i≤z → P i)
    (q : ∀ i,x≤i → i<y → (Q i ↔ P i ∧ i≠x ∧ i≠z)) : Trace Q x y d := by
  induction r with
  | empty => omega
  | @skip i n r e ih =>
    have : z≠i := fun k=>e (full i (by omega) (by omega))
    exact .skip (ih (by omega) (fun _ l h=>q _ l (by omega)))
      (fun p=>e ((q _ (by omega) (by omega)).mp p).1)
  | @take i m n r b h e p g ih =>
    have :=r.lower
    by_cases d : z<i
    · exact .take (ih d (fun _ l h=>q _ l (by omega))) b h e
        ((q _ (by omega) (by omega)).mpr ⟨p,by omega⟩)
        ((q _ (by omega) (by omega)).mpr ⟨g,by omega⟩)
    have after : Trace Q x (z+1) 1 := by
      have init : Trace Q x (x+1) 1 := .skip .empty (by rw [q x (by omega) (by omega)];omega)
      apply Trace.skip
      · apply init.extend (by omega) (by omega) (by omega) _ (by omega)
        intro k b v par;rw [q _ (by omega) (by omega),q _ (by omega) (by omega)]
        exact iff_of_true ⟨full _ (by omega) (by omega),by omega⟩
          ⟨full _ (by omega) (by omega),by omega⟩
      rw [q _ (by omega) (by omega)];omega
    by_cases g : z=i+1
    · subst z;exact after.weaken (by omega)
    have eq : z=i := by omega
    subst z
    have := runCount r
    rw [popfull (fun _ l h=>full _ l (by omega))] at this
    omega

#print axioms finalOdd
#print axioms reroute
end Tall
end
end NearPass.Index
