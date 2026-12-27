import TiltLastBlack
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


theorem redStart (p q r : Bool) (e : p=true) : (openAt (lost p) (crown q) (crown r) 11,
    (0+space p+space q+space r)%2,(!r && q)) ∈ redList := by
  subst p; cases q <;> cases r <;> decide +kernel

theorem redTrace (n : Nat) (h : P (3*a+(3+2*n+3))) (w : Red a j P) (l : j≤3+2*n+3)
    (u : joint a k P (3+2*n+3)=lost (Qbit a P (3+2*n+3)))
    (g : ∀ i, 1≤i → i≤3+2*n+2 → joint a k P i=crown (Qbit a P i))
    (e : lo a P (3+2*n+3)%2=0) :
    CrestRead.inside (joint a k P) Profile.right n (header n (joint a k P) 11)=1 := by
  have := w.odd
  let p := Qbit a P (3+2*n+3)
  let q := Qbit a P (3+2*n+2)
  let r := Qbit a P (3+2*n+1)
  have d := redStart p q r (onB.mpr h)
  rw [show 3+2*n+3=3+2*n+1+1+1 by omega,loGrow a k,loGrow a k,loGrow a k,
      show 3+2*n+1+1+1=3+2*n+3 by omega,show 3+2*n+1+1=3+2*n+2 by omega] at e
  change (lo a P (3+2*n)+space r+space q+space p)%2=0 at e
  rw [show (0+space p+space q+space r)%2=lo a P (3+2*n)%2 by omega] at d
  rw [header,u,g _ (by omega) (by omega),g _ (by omega) (by omega)]
  apply redRun n d (fun i l r => g i l (by omega)) w
  intro b
  have eq : j=3+2*n+2 := by omega
  have q' : q=true := onB.mpr (eq ▸ w.mem)
  have r' : r=false := offB.mpr (w.first _ (by omega) (by omega))
  rw [q',r'];decide

theorem border (r : Nat)
    (e : m+(1+2*r)=k) (l : m+5≤k)
    (u : Profile.slot a P k=lit) (v : Profile.slot a P (k-1)=dark)
    (w : ∀ i, m<i → i<k-1 → Profile.slot a P i=Profile.both) :
    CrestRead.outside m (Profile.slot a P) r 3=11 := by
  cases r with
  | zero => omega
  | succ r =>
    cases r with
    | zero => omega
    | succ r =>
      have inner (n) (b : n≤r) : CrestRead.outside m (Profile.slot a P) n 17=11 := by
        induction n with
        | zero =>
          rw [CrestRead.outside,w _ (by omega) (by omega)]
          decide +kernel
        | succ j ih =>
          rw [CrestRead.outside,w _ (by omega) (by omega),w _ (by omega) (by omega),
            show shrink Profile.both Profile.both 17=17 by decide +kernel]
          exact ih (by omega)
      rw [CrestRead.outside,show m+(1+2*(r+1)+2)=k by omega,u,
        show m+(1+2*(r+1)+1)=k-1 by omega,v,
        show shrink lit dark 3=8 by decide +kernel,
        CrestRead.outside,w _ (by omega) (by omega),w _ (by omega) (by omega),
        show shrink Profile.both Profile.both 8=17 by decide +kernel]
      exact inner r (by omega)

theorem oddCut (s : Bounds a c k m) (u : Live a c k m j P) (odd : lo a P m%2≠0)
    (l : j<t) (r : t≤m) (e : t%2=1) (v : P (3*a+t))
    (first : ∀ z, 1≤z → z<t → P (3*a+z) → z=j) :
    Clear a c k P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=u.lead.low
  let R := duo a c P (3*a+j) (2*a+(k-1))
  have eq (z) (b : z<4*a) : R z ↔ P z ∧ z≠3*a+j ∧ z≠2*a+(k-1) ∧ z<3*a+(k-1) := by
    unfold R;rw [duo_eq];apply and_congr_right;intro;unfold Gone D;omega
  have d (z) (h : z≤k+m) : R (2*a+z) ↔ z≠k+m ∧ z≠k-1 := by
    rw [eq _ (by omega),u.row _ (by omega) (by omega)];omega
  have q (z) (h : z≤k+m) : R (3*a+z) ↔ P (3*a+z) ∧ z≠j ∧ z<k-1 := by
    rw [eq _ (by omega)];apply and_congr_right;intro;omega
  have f : Ready a c R := (u.f.keep s.toSize (by omega : 2*a≤3*a+j)).keep s.toSize (by omega)
  have cap : ∀ z, R z → z<4*a := fun _ p => u.cap _ p.1.1
  have tip' : Profile.tip a R=Profile.right := by
    simp only [Profile.tip,Profile.right,Tip.mk.injEq,onB,offB]
    refine ⟨?_,(eq _ (by omega)).mpr ⟨u.q,by omega,by omega,by omega⟩,by intro h;have :=cap _ h;omega⟩
    rw [eq _ (by omega),u.row _ (by omega) (by omega)];omega
  have hi : Profile.slot a R k=lit := by
    rw [slotLit,q _ (by omega),d _ (by omega)];omega
  have pen : Profile.slot a R (k-1)=dark := by
    rw [slotDark,q _ (by omega),d _ (by omega)];omega
  have rest (i) (l : m<i) (h : i<k-1) : Profile.slot a R i=Profile.both := by
    rw [slotBoth,q _ (by omega),d _ (by omega)]
    exact ⟨⟨u.mid _ l (by omega),by omega,by omega⟩,by omega⟩
  have red : Red a t R := by
    refine ⟨by omega,e,(q _ (by omega)).mpr ⟨v,by omega,by omega⟩,?_⟩
    intro z b h f
    have :=first _ b h f.1.1; have :=(q _ (by omega)).mp f;omega
  have p : lo a P m+1=lo a R m := by
    apply holeGain (by omega) (by omega) u.lead.mem
    intro z b h;rw [q _ (by omega)];apply and_congr_right;intro;omega
  have val : Loss a c off R := by
    obtain ⟨n,r'⟩ : ∃ n, 3+2*n+3=m := ⟨(m-6)/2,by omega⟩
    have :=s.odd
    obtain ⟨o,b⟩ : ∃ o, m+(1+2*o)=k := ⟨(k-m)/2,by omega⟩
    rw [←lowerBoard s.toSize (CrestWord.certify b r') f (fun z p => Nat.le_of_lt (cap z p)),
      calculate,tip',border o b (by omega) hi pen rest]
    have :=u.bound
    have jt : j<m := by omega
    have top : R (3*a+(3+2*n+3)) :=
      (q _ (by omega)).mpr ⟨u.tail _ (by omega) (by omega),by omega,by omega⟩
    refine redTrace n top red (by omega) (lostAt ((d _ (by omega)).mpr (by omega)) ?_ ?_) ?_
      (by rw [r'];omega)
    · rw [Nat.add_assoc,d _ (by omega)];omega
    · rw [Nat.add_assoc,q _ (by omega)];omega
    intro i b h
    apply crownAt ((d _ (by omega)).mpr (by omega))
    · rw [Nat.add_assoc,d _ (by omega)];omega
    rw [Nat.add_assoc,q _ (by omega)];omega
  exact ⟨2*a+(k-1),⟨(u.row _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,
    fun _ _ _ => .inr (by unfold D;omega),val⟩

#print axioms oddCut


end Tilt
end
end Screen.DuoPass.FifthHigh

