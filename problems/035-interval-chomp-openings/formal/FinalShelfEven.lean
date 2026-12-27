import FinalShelfReply
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000


structure Active (a c k m j : Nat) (P : Board) : Prop extends Base a c k m j P where
  low : lo a P m%2=0
  head : ∀ t, 1≤t → t≤2 → P (3*a+k+t)
  tail : ∀ t, m-2≤t → t≤m → P (3*a+t)

theorem Active.high (u : Active a c k m j P) : hi a k P m%2=0 := by
  have :=u.low;have :=u.parity;omega

theorem Active.before (s : Bounds a c k m) (u : Active a c k m j P) : j≤m-2 := by
  have :=s.l
  apply Classical.byContradiction; intro e
  exact u.lead.first (m-2) (by omega) (by omega) (u.tail _ (by omega) (by omega))

theorem evenCut (s : Bounds a c k m) (u : Base a c k m j P)
    (p : P (3*a+i)) (range : (1≤i ∧ i≤m) ∨ (k<i ∧ i≤k+m))
    (l : 2≤t) (r : t≤m) (e : t%2=0) (v : P (3*a+t)) (ne : t≠i)
    (first : ∀ z, 1≤z → z<t → P (3*a+z) → z=i) :
    Clear a c k P (3*a+i) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R := duo a c P (3*a+i) (3*a+(m+1))
  have eq (z) (b : z<4*a) : R z ↔ P z ∧ z≠3*a+i ∧ z≠3*a+(m+1) := by
    unfold R;rw [duo_eq];apply and_congr_right;intro;unfold Gone D;omega
  have g : Strip a c k m R := by
    refine ⟨(u.f.keep s.toSize (by omega : 2*a≤3*a+i)).keep s.toSize (by omega),
      fun _ p => u.cap _ p.1.1,?_,?_,?_,?_⟩
    · intro z b d;rw [eq _ (by omega),u.row z b d];omega
    · rw [eq _ (by omega)];exact ⟨u.q,by omega,by omega⟩
    · exact fun h => u.top h.1.1
    exact fun h => u.pen h.1.1
  have w : Bright a t R := by
    refine ⟨l,e,(eq _ (by omega)).mpr ⟨v,by omega,by omega⟩,?_⟩
    intro z b d f
    have :=first _ b d f.1.1; have :=(eq _ (by omega)).mp f;omega
  have q : (lo a R m+hi a k R m)%2=1 := by
    have :=u.parity
    rcases range with A|A
    · have h : lo a P m+1=lo a R m := by
        apply holeGain A.1 (by omega) p
        intro z b d;rw [eq _ (by omega)];apply and_congr_right;intro;omega
      have h' : hi a k R m=hi a k P m := by
        apply holeEq;intro z b d;rw [eq _ (by omega)];apply and_iff_left;omega
      omega
    have h : hi a k P m+1=hi a k R m := by
      apply holeGain (by omega) (by omega) p
      intro z b d;rw [eq _ (by omega)];apply and_congr_right;intro;omega
    have h' : lo a R m=lo a P m := by
      apply holeEq;intro z b d;rw [eq _ (by omega)];apply and_iff_left;omega
    omega
  refine ⟨3*a+(m+1),⟨u.mid _ (by omega) (by omega),by unfold D;omega⟩,
    fun _ _ _ => .inr (by unfold D;omega),g.law s true ?_ w r q⟩
  intro z b d
  change R (3*a+z) ↔ _
  rw [eq _ (by omega),and_iff_right (u.mid _ b d)]
  simp;omega

#print axioms evenCut

end UpperShelf
end
end Screen.DuoPass.FifthHigh
