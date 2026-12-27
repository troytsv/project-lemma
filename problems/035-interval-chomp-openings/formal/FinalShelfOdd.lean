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


theorem oddCut (s : Bounds a c k m) (u : Active a c k m j P)
    (l : j<t) (r : t≤m) (e : t%2=1) (v : P (3*a+t))
    (first : ∀ z, 1≤z → z<t → P (3*a+z) → z=j) :
    Clear a c k P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=u.lead.low
  let R := duo a c P (3*a+j) (2*a+k)
  have eq (z) (b : z<4*a) : R z ↔ P z ∧ z≠3*a+j ∧ z≠2*a+k ∧ z<3*a+k := by
    unfold R;rw [duo_eq];apply and_congr_right;intro;unfold Gone D;omega
  have d (z) (h : z≤k+m) : R (2*a+z) ↔ z≠k+m ∧ z≠k := by
    rw [eq _ (by omega),u.row _ (by omega) (by omega)];omega
  have q (z) (h : z≤k+m) : R (3*a+z) ↔ P (3*a+z) ∧ z≠j ∧ z<k := by
    rw [eq _ (by omega)];apply and_congr_right;intro;omega
  have f : Ready a c R := (u.f.keep s.toSize (by omega : 2*a≤3*a+j)).keep s.toSize (by omega)
  have cap : ∀ z, R z → z<4*a := fun _ p => u.cap _ p.1.1
  have tip' : Profile.tip a R=Profile.right := by
    simp only [Profile.tip,Profile.right,Tip.mk.injEq,onB,offB]
    refine ⟨?_,(eq _ (by omega)).mpr ⟨u.q,by omega,by omega,by omega⟩,by intro h;have :=cap _ h;omega⟩
    rw [eq _ (by omega),u.row _ (by omega) (by omega)];omega
  have edge : Edge a k m R Profile.dark Profile.both Profile.both := by
    intro i b h
    by_cases w : i=k
    · rw [ite_eq_left w,slotDark,q _ (by omega),d _ (by omega)];omega
    rw [ite_eq_right w,ite_self,slotBoth,q _ (by omega),d _ (by omega)]
    exact ⟨⟨u.mid _ b h,by omega,by omega⟩,by omega⟩
  have red : Red a t R := by
    refine ⟨by omega,e,(q _ (by omega)).mpr ⟨v,by omega,by omega⟩,?_⟩
    intro z b h f
    have :=first _ b h f.1.1; have :=(q _ (by omega)).mp f;omega
  have p : lo a P m+1=lo a R m := by
    apply holeGain (by omega) (by omega) u.lead.mem
    intro z b h;rw [q _ (by omega)];apply and_congr_right;intro;omega
  have val : Loss a c off R := by
    obtain ⟨n,r'⟩ : ∃ n, 3+2*n+3=m := ⟨(m-6)/2,by omega⟩
    apply (transfer s f cap tip' edge (s':=9) (d:=13) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) r').mpr
    have lo' :=u.low
    refine redTrace n red (by omega) (lostAt ((d _ (by omega)).mpr (by omega)) ?_ ?_) ?_
      (by rw [r'];omega)
    · rw [Nat.add_assoc,d _ (by omega)];omega
    · rw [Nat.add_assoc,q _ (by omega)];omega
    intro i b h
    apply crownAt ((d _ (by omega)).mpr (by omega))
    · rw [Nat.add_assoc,d _ (by omega)];omega
    rw [Nat.add_assoc,q _ (by omega)];omega
  exact ⟨2*a+k,⟨(u.row _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,
    fun _ _ _ => .inr (by unfold D;omega),val⟩

#print axioms oddCut

end UpperShelf
end
end Screen.DuoPass.FifthHigh
