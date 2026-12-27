import NearLineMiddlePassIsleStep
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1800000

open Anchor.Reserve
variable {u v w q d : Nat}

namespace Tops
open Switch


def Kind (a c : Nat) (P : Board) := Top3 a c P ∨ Top2 a c P ∨ Top1 a c P

def Term (a c : Nat) (P : Board) := ∃ u, c-5≤u ∧ u<c-2 ∧ P (3*a+u) ∧
    Trace P (3*a) (3*a+u) 3 ∧ (∀ z,3*a+u<z → z<3*a+(c-2) → ¬P z)

theorem Kind.term (s : Size a c) (f : Kind a c P) : Term a c P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  rcases f with ⟨tr,k⟩|⟨tr,u,l,b,h,g,v⟩|⟨w,u,ww,l,b,tr,h,g,v⟩
  · refine ⟨c-3,by omega,by omega,k _ (by omega) (by omega),?_,by intros;omega⟩
    exact tr.extend (by omega) (by omega) (by omega)
      (fun _ _ _ _=>iff_of_true (k _ (by omega) (by omega)) (k _ (by omega) (by omega))) (by omega)
  · refine ⟨u,l,b,(v _ (by omega) (by omega)).mpr (by omega),?_,
      fun _ _ _=>by rw [v _ (by omega) (by omega)];omega⟩
    have d : Trace P (3*a) (3*a+h) 2 :=
      tr.extend (by omega) (by omega) (by omega)
        (by intro z j r e;rw [v _ j (by omega),v _ (by omega) (by omega)];omega) (by omega)
    exact (d.fill (by omega) (by intro z j r;rw [v _ (by omega) (by omega)];omega)).weaken (by omega)
  refine ⟨u,by omega,b,(v _ (by omega) (by omega)).mpr (by omega),?_,
    fun _ _ _=>by rw [v _ (by omega) (by omega)];omega⟩
  have d : Trace P (3*a) (3*a+(w+2)) 1 :=
    tr.extend (by omega) (by omega) (by omega)
      (by intro z j r e;rw [v _ j (by omega),v _ (by omega) (by omega)];omega) (by omega)
  rcases g with rfl|⟨w',rfl⟩
  · exact (d.fill (by omega) (by intro z j r;rw [v _ (by omega) (by omega)];omega)).weaken (by omega)
  have n : Trace P (3*a) (3*a+(c-6)) 2 :=
    (d.fill (by omega) (by intro z j r;rw [v _ (by omega) (by omega)];omega)).weaken (by omega)
  have m : Trace P (3*a) (3*a+(c-4)) 2 :=
    n.extend (by omega) (by omega) (by omega)
      (by intro z j r e;rw [v _ (by omega) (by omega),v _ (by omega) (by omega)];omega) (by omega)
  exact (m.fill (by omega) (by intro z j r;rw [v _ (by omega) (by omega)];omega)).weaken (by omega)

theorem Term.stats (s : Size a c) (f : Term a c P) :
    weight a c P%2=1 ∧ ¬Bad a c P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  obtain ⟨u,l,h,p,tr,d⟩:=f
  by_cases b:c-4≤u
  · exact Tall.finalOdd s ⟨u,b,h,p,tr,d⟩

  have r := Tall.runCount tr
  have cnt : pop P (3*a) (3*a+(c-2))%2=1 := by
    rw [Gap.add _ (j:=3*a+u) (by omega) (by omega),
      popSingle (l:=3*a+u) (by omega) (by omega) p (by
        intro z l' v p;exact Classical.byContradiction fun n=>d z (by omega) v p)]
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
  have lower : 3*a+(v-1) < 3*a+u := Nat.lt_of_not_ge (fun w=>z.2 ((show 3*a+u=3*a+(v-1) by omega) ▸ p))
  have :=Tall.boundary tr (by omega) lower z.2
  rw [Gap.add _ (j:=3*a+q) (by omega) (by omega)] at this cnt
  omega

theorem Term.low (s : Size a c) (wl : WideLaw a c) (ox : OddExit a c) (f : Term a c P)
    (g : Core a c i P) (l : 2≤t) (v : t<c-2) (e : t%2=0) : Quiet a c P (a+t) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  obtain ⟨u,h,r,_,m,_⟩:=f
  apply actRow s wl ox g l v e
  rcases m.trim (i:=3*a+(t-1)) (by omega) (by omega) with q|⟨d,j,r,w,z,u,p,q⟩
  · exact .left q
  rw [show 3*a+(t-1)-1=3*a+(t-2) by omega] at u p
  exact .right (.inl rfl) (u.weaken (by omega)) p q (by intros;omega)


end Tops

end
end NearPass.Index
