import TiltLastSky
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Tilt
open UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000



def drift (a k m t : Nat) (odd : Bool) := if odd then 3*a+k+t else 3*a+(m+1)

theorem Rich.air (s : Bounds a c k m) (u : Rich a c k m j P)
    (full : ∀ i,1≤i → i≤m-2 → P (3*a+k+i)) (low : lo a P m%2=0)
    (odd : Bool) (l : 2≤t) (r : t≤m-4) (e : t%2=0) (g : odd=true → 2<t)
    (h : P (3*a+t) ↔ odd=true) (tail : ∀ i,t<i → i≤m → P (3*a+i)) :
    Loss a c off (duo a c P (3*a-2) (drift a k m t odd)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let y :=drift a k m t odd
  let R :=duo a c P (3*a-2) y
  have span : 3*a+m<y ∧ y<4*a-3 := by unfold y drift;split <;> omega
  have eq (z) (w : z<4*a) : R z ↔ P z ∧ z≠3*a-2 ∧ z≠y := by
    unfold R;rw [duo_eq];apply and_congr_right;intro p
    have e₁ : z≠3*a+k+m := by rintro rfl;exact u.top p
    have e₂ : z≠3*a+k+(m-1) := by rintro rfl;exact u.pen p
    unfold Gone D;omega
  have d (i) (w : i<a) : R (2*a+i) ↔ i<k+(m-1) := by
    rw [eq _ (by omega),u.row _ (by omega) (by omega)];omega
  have q (i) (w : i≤m) : R (3*a+i) ↔ P (3*a+i) := by
    rw [eq _ (by omega)];apply and_iff_left;omega
  have joint' (i) (b : 1≤i) (v : i≤m-2) :
      joint a k R i=⟨ink R (3*a+i),true,ink R (3*a+k+i),true⟩ := by
    rw [joint,onB.mpr ((d _ (by omega)).mpr (by omega)),
      onB.mpr (show R (2*a+k+i) by rw [Nat.add_assoc,d _ (by omega)];omega)]
  have high (i) (b : 1≤i) (v : i≤m-2) : R (3*a+k+i) ↔ odd=false ∨ i≠t := by
    rw [eq _ (by omega),and_iff_right (full _ b v)]
    unfold y drift;cases odd <;> simp <;> omega
  have last (i) (b : m-1≤i) (v : i≤m) : joint a k R i=lost true := by
    simp only [joint,lost,Joint.mk.injEq,onB,offB]
    refine ⟨(q _ v).mpr (u.tail _ (by omega) v),(d _ (by omega)).mpr (by omega),?_,
      by rw [Nat.add_assoc,d _ (by omega)];omega⟩
    intro p
    rcases (show i=m ∨ i=m-1 by omega) with a|a
    · subst i;exact u.top p.1.1
    rw [a] at p;exact u.pen p.1.1
  have gold (i) (b : t<i) (v : i≤m-2) : joint a k R i=solid := by
    rw [joint' _ (by omega) v,onB.mpr ((q _ (by omega)).mpr (tail _ b (by omega))),
      onB.mpr ((high _ (by omega) v).mpr (.inr (by omega)))];rfl
  have f : Ready a c R := (u.f.keep s.toSize (by omega : 2*a≤3*a-2)).keep s.toSize (by omega)
  refine ZeroRead.check (P:=R) s (if odd then .full else .dent) f
    ((d 0 (by omega)).mpr (by omega)) ((q 0 (by omega)).mpr u.q)
    (fun _ p=>u.cap _ p.1.1) ?_ ?_
  · intro i b v;refine ⟨?_,(d _ (by omega)).mpr (by omega)⟩
    rw [eq _ (by omega),and_iff_right (u.mid _ b v)]
    unfold y drift;cases odd <;> simp [ZeroRead.Lane.atV] <;> omega
  intro n b
  rw [header,last _ (by omega) (by omega),last _ (by omega) (by omega),gold _ (by omega) (by omega)]
  refine sky n (odd:=odd) ?_ l e (by omega) g ?_ ?_ ?_ ?_ (fun _ i h=>gold _ i (by omega))
  · cases odd <;> unfold state <;> decide +kernel
  · have v : lo a R (3+2*n)=lo a P (m-3) := by
      rw [show 3+2*n=m-3 by omega];apply holeEq;intro z l v;exact q _ (by omega)
    rw [v,u.lowAt s];exact low
  · intro i b w
    rw [joint' _ b (by omega),onB.mpr ((high _ b (by omega)).mpr (.inr (by omega)))]
    cases ink R (3*a+i) <;> decide
  · have :=u.lead.low
    rw [joint' _ (by omega) (by omega),onB.mpr ((high _ (by omega) (by omega)).mpr (.inr (by omega))),
      offB.mpr (mt (q _ (by omega)).mp (u.lead.first _ (by omega) (by omega)))]
    rfl
  rw [joint' _ (by omega) (by omega)]
  have w : R (3*a+t) ↔ odd=true := (q _ (by omega)).trans h
  have v : R (3*a+k+t) ↔ odd=false := (high _ (by omega) (by omega)).trans (or_iff_left (by omega))
  split
  · next g=>rw [onB.mpr (w.mpr g),offB.mpr (mt v.mp (by simp [g]))];rfl
  next g=>rw [offB.mpr (mt w.mp g),onB.mpr (v.mpr (by cases odd <;> first | rfl | exact (g rfl).elim))];rfl
#print axioms Rich.air

end Tilt
end
end Screen.DuoPass.FifthHigh

