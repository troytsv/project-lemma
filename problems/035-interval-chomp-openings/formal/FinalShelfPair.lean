import FinalShelfEven
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000


structure Alt (a c m : Nat) (P Q : Board) : Prop where
  f : Ready a c Q
  cap : ∀ z, Q z → z<4*a
  eq : ∀ z, z<4*a → (Q z ↔ (P z ∧ z≠3*a+(m+1)) ∨ z=4*a-2)
  no : ¬Loss a c off Q

structure Lane (a k m : Nat) (R : Board) : Prop where
  d : ∀ i, i≤k → R (2*a+i)
  q : R (3*a)
  cap : ∀ z, R z → z<4*a
  mid : ∀ i, m<i → i≤k → (R (3*a+i) ↔ i≠m+1)

theorem Lane.read (s : Bounds a c k m) (u : Lane a k m R) (f : Ready a c R)
    (e : 3+2*n+3=m) : Loss a c off R ↔ CrestRead.inside (joint a k R) Profile.right n
      (header n (joint a k R) 16)=1 := by
  have :=s.l;have :=s.w
  have tip' : Profile.tip a R=Profile.right := by
    simp only [Profile.tip,Profile.right,Tip.mk.injEq,onB,offB]
    exact ⟨u.d 0 (by omega),u.q,by intro p;have :=u.cap _ p;omega⟩
  have edge : Edge a k m R Profile.both Profile.both lit := by
    intro i b h
    by_cases w : i=m+1
    · rw [ite_eq_right (by omega),ite_eq_left w,slotLit,u.mid _ b h]
      exact ⟨fun e => e w,u.d _ h⟩
    rw [ite_eq_right w,ite_self,slotBoth,u.mid _ b h]
    exact ⟨w,u.d _ h⟩
  exact transfer s f u.cap tip' edge (s':=12) (d:=16) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) e

theorem Active.lane (s : Bounds a c k m) (u : Active a c k m j P)
    (cap : ∀ z, R z → z<4*a)
    (h : ∀ z, z<3*a+k+1 → z<3*a-2 ∨ 3*a≤z → (R z ↔ P z ∧ z≠3*a+(m+1))) :
    Lane a k m R := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine ⟨?_,(h _ (by omega) (by omega)).mpr ⟨u.q,by omega⟩,cap,?_⟩
  · intro i b
    rw [h _ (by omega) (by omega),u.row _ (by omega) (by omega)];omega
  intro i l b
  rw [h _ (by omega) (by omega),and_iff_right (u.mid _ l b)]
  omega

theorem pairCut (s : Bounds a c k m) (u : Active a c k m j P) (v : Alt a c m P Q) :
    Clear a c k P (3*a-2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R := duo a c P (3*a-2) (3*a+(m+1))
  have f : Ready a c R := (u.f.keep s.toSize (by omega : 2*a≤3*a-2)).keep s.toSize (by omega)
  have cap : ∀ z, R z → z<4*a := fun _ p => u.cap _ p.1.1
  have eq (z) (b : z<4*a) : R z ↔ P z ∧ z≠3*a+(m+1) ∧ z≠3*a-2 ∧ z<4*a-2 := by
    unfold R;rw [duo_eq];apply and_congr_right;intro;unfold Gone D;omega
  have h := u.lane s cap (by
    intro z b h;rw [eq _ (by omega)];apply and_congr_right;intro;omega)
  have h' := u.lane s v.cap (by
    intro z b h;rw [v.eq _ (by omega)];apply or_iff_left;omega)
  have nd (i) (d : 1≤i) (l : i≤m) : R (2*a+k+i) ↔ i<m-1 := by
    rw [eq _ (by omega),u.row _ (by omega) (by omega)];omega
  have rd (i) (l : i≤m) : R (3*a+i) ↔ P (3*a+i) := by
    rw [eq _ (by omega)];apply and_iff_left;omega
  have t (i) (l : m-2≤i) (d : i≤m) : R (3*a+i) := (rd _ d).mpr (u.tail _ l d)
  have w : Bright a j R := by
    refine ⟨u.lead.low,u.lead.even,(rd _ u.bound).mpr u.lead.mem,?_⟩
    exact fun i l d p => u.lead.first _ l d p.1.1
  have b : lo a R m=lo a P m := holeEq fun _ _ d => rd _ (by omega)
  have e : hi a k R m=hi a k P m := by
    apply holeEq;intro i l d;rw [eq _ (by omega)]
    have := u.pen;have :=u.top
    by_cases r : i=k+m
    · rw [show 3*a+i=3*a+k+m by omega];simp [*]
    by_cases r : i=k+(m-1)
    · rw [show 3*a+i=3*a+k+(m-1) by omega];simp [*]
    apply and_iff_left;omega
  have d (i) (l : 1≤i) (r : i≤m-2) : joint a k Q i=joint a k R i := by
    have same (z) (b : z<4*a-2) (o : z≠3*a-2) : ink Q z=ink R z := by
      have W : Q z ↔ R z := by
        rw [v.eq _ (by omega),eq _ (by omega),or_iff_left (by omega)]
        apply and_congr_right;intro;omega
      by_cases p : Q z
      · rw [onB.mpr p,onB.mpr (W.mp p)]
      rw [offB.mpr p,offB.mpr (mt W.mpr p)]
    unfold joint
    rw [same (3*a+i) (by omega) (by omega),same (2*a+i) (by omega) (by omega),
      same (3*a+k+i) (by omega) (by omega),same (2*a+k+i) (by omega) (by omega)]
  have last (i) (l : m-1≤i) (r : i≤m) : joint a k R i=lost true := by
    simp only [joint,lost,Joint.mk.injEq,onB,offB]
    exact ⟨t i (by omega) r,h.d _ (by omega),by rw [eq _ (by omega)];omega,
      by rw [nd _ (by omega) r];omega⟩
  have qt (i) (l : m-1≤i) (r : i≤m) : Q (3*a+i) :=
    (v.eq _ (by omega)).mpr (.inl ⟨u.tail _ (by omega) r,by omega⟩)
  have last' : joint a k Q m=lost true := by
    simp only [joint,lost,Joint.mk.injEq,onB,offB]
    refine ⟨qt m (by omega) (by omega),h'.d _ (by omega),?_,?_⟩
    · rw [v.eq _ (by omega),or_iff_left (by omega)];exact fun p => u.top p.1
    rw [v.eq _ (by omega),u.row _ (by omega) (by omega)];omega
  have pen : joint a k Q (m-1)=Profile.solid := by
    simp only [joint,Profile.solid,Joint.mk.injEq,onB]
    refine ⟨qt _ (by omega) (by omega),h'.d _ (by omega),?_,?_⟩
    · exact (v.eq _ (by omega)).mpr (.inr (by omega))
    rw [v.eq _ (by omega),u.row _ (by omega) (by omega)];omega
  have val : Loss a c off R := by
    obtain ⟨n,r⟩ : ∃ n, 3+2*n+3=m := ⟨(m-6)/2,by omega⟩
    apply (h.read s f r).mpr
    exact (dualTrace n w (last _ (by omega) (by omega)) (last _ (by omega) (by omega))
      (onB.mpr (t _ (by omega) (by omega)))
      (fun _ l r' => glyphAt (h.d _ (by omega)) ((nd _ l (by omega)).mpr (by omega)))
      (by rw [r,b];exact u.low) (by rw [r,e];exact u.high)
      (fun _ l r' => d _ l (by omega)) (by rw [r]; exact last')
      (by rw [show 3+2*n+2=m-1 by omega];exact pen)).resolve_right (fun p => v.no ((h'.read s v.f r).mpr p))
  exact ⟨3*a+(m+1),⟨u.mid _ (by omega) (by omega),by unfold D;omega⟩,
    fun _ _ _ => .inr (by unfold D;omega),val⟩

#print axioms pairCut

end UpperShelf
end
end Screen.DuoPass.FifthHigh
