import ZeroPassBroken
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


structure Live (a c k m j : Nat) (P : Board) : Prop extends Base a c k m j P where
  head : ∀ t, 1≤t → t≤2 → P (3*a+k+t)
  tail : ∀ t, m-2≤t → t≤m → P (3*a+t)

theorem Live.even (u : Live a c k m j P) (pe : lo a P m%2=0) : Active a c k m j P :=
  ⟨u.toBase,pe,u.head,u.tail⟩

theorem blackFin : (blackList.all fun d => bitList.all fun p =>
    if (space p+1)%2=d.2 then
      doneAt (black p) (black true) (⟨false,false,false,true⟩ : Joint) Profile.noQ d.1 == 1
    else true)=true := by decide +kernel

theorem blackRun (n : Nat) {s : Nat} (h : (s,hi a k P (3+2*n)%2) ∈ blackList)
    (g : ∀ i, 3≤i → i≤3+2*n → joint a k P i=black (Hbit a k P i))
    (one : joint a k P 1=(⟨false,false,false,true⟩ : Joint)) (two : joint a k P 2=black true) :
    CrestRead.inside (joint a k P) Profile.noQ n s=1 := by
  induction n generalizing s with
  | zero =>
    change (s,hi a k P 3%2) ∈ blackList at h
    have t := List.all_eq_true.mp (List.all_eq_true.mp blackFin _ h) _ (asBit (Hbit a k P 3))
    have b : (space (Hbit a k P 3)+1)%2=hi a k P 3%2 := by
      have n : hi a k P 0=0 := pop0 (by intro z l u;omega)
      rw [show 3=0+1+1+1 by rfl,hiGrow,hiGrow,hiGrow,n,show 0+1=1 by rfl,
        show 1+1=2 by rfl,show 2+1=3 by rfl,one,two]
      change (space (Hbit a k P 3)+1)%2=(0+1+0+space (Hbit a k P 3))%2
      unfold space; cases Hbit a k P 3 <;> decide
    rw [CrestRead.inside,g _ (by omega) (by omega),two,one]
    simpa only [ite_eq_left b,beq_iff_eq] using t
  | succ n ih =>
    have t := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp blackStep _ h) _ (asBit (Hbit a k P (3+2*n+2))))
      _ (asBit (Hbit a k P (3+2*n+1))))
    rw [CrestRead.inside,g _ (by omega) (by omega),g _ (by omega) (by omega)]
    apply ih _ (fun i l b => g _ l (by omega))
    have eq : (hi a k P (3+2*(n+1))%2+space (Hbit a k P (3+2*n+2))+
        space (Hbit a k P (3+2*n+1)))%2=hi a k P (3+2*n)%2 := by
      rw [show 3+2*(n+1)=3+2*n+1+1 by omega,hiGrow,hiGrow,
        show 3+2*n+1+1=3+2*n+2 by omega,g _ (by omega) (by omega),g _ (by omega) (by omega)]
      simp only [black];omega
    dsimp only at t;rw [eq] at t;exact t
theorem blackTrace (n : Nat)
    (u : joint a k P (3+2*n+3)=lost false)
    (g : ∀ i, 3≤i → i≤3+2*n+2 → joint a k P i=black (Hbit a k P i))
    (one : joint a k P 1=⟨false,false,false,true⟩) (two : joint a k P 2=black true)
    (h : ¬P (3*a+k+(3+2*n+2))) (e : hi a k P (3+2*n+3)%2=0) :
    CrestRead.inside (joint a k P) Profile.noQ n (header n (joint a k P) 6)=1 := by
  have d : Hbit a k P (3+2*n+2)=false := offB.mpr h
  let y := Hbit a k P (3+2*n+1)
  rw [show 3+2*n+3=3+2*n+1+1+1 by omega,hiGrow,hiGrow,hiGrow,
    show 3+2*n+1+1+1=3+2*n+3 by omega,show 3+2*n+1+1=3+2*n+2 by omega,u,
    g (3+2*n+2) (by omega) (by omega),d] at e
  change (hi a k P (3+2*n)+space y+1+1)%2=0 at e
  have b : space y≤1 := by unfold space;cases y <;> decide
  have t := blackStart y
  rw [show space y=hi a k P (3+2*n)%2 by omega] at t
  rw [header,u,g _ (by omega) (by omega),d,g _ (by omega) (by omega)]
  exact blackRun n t (fun i l r => g i l (by omega)) one two

theorem zeroCut (s : Bounds a c k m) (u : Live a c k m j P) (odd : lo a P m%2≠0) :
    Clear a c k P (3*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=u.lead.low
  let R := duo a c P (3*a) (2*a+1)
  have d (z) (l : 2*a≤z) (r : z<3*a) : R z ↔ z≠3*a-1 ∧ z≠2*a+1 := by
    unfold R;rw [duo_eq,u.row z l r];unfold Gone D;omega
  have q (z) (l : 3*a≤z) (r : z≤3*a+k+1) : ¬R z := by
    by_cases e : z=3*a+1
    · subst z;exact fun h => u.lead.first _ (by omega) (by omega) h.1.1
    unfold R;rw [duo_eq];unfold Gone D;omega
  have h (z) (l : k+2≤z) (r : z<k+m+1) : R (3*a+z) ↔ P (3*a+z) := by
    unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega
  have high : hi a k R m=hi a k P m+1 := by
    have b : pop (CrestPass.hole a P) (k+1) (k+2)=0 := by
      apply pop0;intro z l r x
      apply x
      rw [show 3*a+z=3*a+k+(z-k) by omega]
      exact u.head _ (by omega) (by omega)
    unfold hi
    rw [Rim.popAdd _ (j:=k+2) (by omega) (by omega),
        Rim.popAdd (CrestPass.hole a P) (j:=k+2) (l:=k+1) (r:=k+m+1) (by omega) (by omega),
        b,holeEq h,popfull (P:=CrestPass.hole a R) (l:=k+1) (r:=k+2) (fun z l r => q _ (by omega) (by omega))]
    omega
  have f : Ready a c R := (u.f.keep s.toSize (by omega : 2*a≤3*a)).keep s.toSize (by omega)
  have cap : ∀ z, R z → z<4*a := fun _ p => u.cap _ p.1.1
  have tip' : Profile.tip a R=Profile.noQ := by
    simp only [Profile.tip,Profile.noQ,Tip.mk.injEq,onB,offB]
    exact ⟨(d _ (by omega) (by omega)).mpr (by omega),q _ (by omega) (by omega),
      by intro h;have :=cap _ h;omega⟩
  have edge : Edge a k m R Profile.lit Profile.lit Profile.lit := by
    intro i b h
    rw [ite_self,ite_self,slotLit,d (2*a+i) (by omega) (by omega)]
    exact ⟨q _ (by omega) (by omega),by omega⟩
  have val : Loss a c off R := by
    obtain ⟨n,r'⟩ : ∃ n, 3+2*n+3=m := ⟨(m-6)/2,by omega⟩
    apply (transfer s f cap tip' edge (s':=3) (d:=6) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) r').mpr
    have high' :=u.parity
    refine blackTrace n ?_ ?_ ?_ ?_ ?_ (by rw [r'];omega)
    · rw [r']
      simp only [joint,lost,Joint.mk.injEq,onB,offB]
      exact ⟨q _ (by omega) (by omega),(d _ (by omega) (by omega)).mpr (by omega),
        fun e => u.top e.1.1,by rw [d _ (by omega) (by omega)];omega⟩
    · intro i l r
      simp only [joint,black,Hbit,Joint.mk.injEq,onB,offB]
      exact ⟨q _ (by omega) (by omega),(d _ (by omega) (by omega)).mpr (by omega),
        trivial,(d _ (by omega) (by omega)).mpr (by omega)⟩
    · simp only [joint,Joint.mk.injEq,onB,offB]
      exact ⟨q _ (by omega) (by omega),by rw [d _ (by omega) (by omega)];omega,
        q _ (by omega) (by omega),(d _ (by omega) (by omega)).mpr (by omega)⟩
    · simp only [joint,black,Joint.mk.injEq,onB,offB]
      exact ⟨q _ (by omega) (by omega),(d _ (by omega) (by omega)).mpr (by omega),
        by rw [Nat.add_assoc,h _ (by omega) (by omega),←Nat.add_assoc];exact u.head _ (by omega) (by omega),
        (d _ (by omega) (by omega)).mpr (by omega)⟩
    rw [show 3+2*n+2=m-1 by omega]; exact fun e => u.pen e.1.1
  exact ⟨2*a+1,⟨(u.row _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,
    fun _ _ _ => .inr (by unfold D;omega),val⟩

#print axioms zeroCut

end Tilt
end
end Screen.DuoPass.FifthHigh

