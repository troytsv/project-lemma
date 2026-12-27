import TiltNestGarden
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Croft
open UpperShelf
open Screen.Coast
variable {a c k m n r i j h g l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000


open Tilt
theorem Garden.mark (s : Bounds a c k m) (u : Garden a c k m b g h t P)
    (l : 2≤i) (r : i<t) : ∃ y, cut a c P (2*a+(k+i)) y ∧ Loss a c off (duo a c P (2*a+(k+i)) y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=u.l;have :=u.ge;have :=u.le;have :=u.top;have :=u.hE;have :=u.tE;have :=u.gO
  let R := duo a c P (2*a+(k+i)) (2*a+k)
  have eq (z) (b : z<4*a) : R z ↔ P z ∧ z≠2*a+(k+i) ∧ z≠2*a+k ∧ z<3*a+k := by
    unfold R;rw [duo_eq];apply and_congr_right;intro;unfold Gone D;omega
  have d (z) (h : z≤k+m) : R (2*a+z) ↔ z<k+t+1 ∧ z≠k+i ∧ z≠k := by
    rw [eq _ (by omega),u.d _ (by omega)];omega
  have q (z) (h : z≤k+m) : R (3*a+z) ↔ P (3*a+z) ∧ z<k := by
    rw [eq _ (by omega)];apply and_congr_right;intro;omega
  have f : Ready a c R := (u.f.keep s.toSize (by omega : 2*a≤2*a+(k+i))).keep s.toSize (by omega)
  have cap : ∀ z, R z → z<4*a := by
    intro z p;by_cases l:z<4*a
    · exact l
    have :=u.cap _ p.1.1 (by omega);have d' : ¬D a c (2*a+k) z :=p.2;unfold D at d';omega
  have tip' : Profile.tip a R=Profile.right := by
    simp only [Profile.tip,Profile.right,Tip.mk.injEq,onB,offB]
    refine ⟨?_,(eq _ (by omega)).mpr ⟨u.zeroQ,by omega,by omega,by omega⟩,by intro h;have :=cap _ h;omega⟩
    rw [←Nat.add_zero (2*a),d _ (by omega)];omega
  have edge : Edge a k m R Profile.dark Profile.both Profile.both := by
    intro j b h
    by_cases w : j=k
    · rw [ite_eq_left w,slotDark,q _ (by omega),d _ (by omega)];omega
    rw [ite_eq_right w,ite_self,slotBoth,q _ (by omega),d _ (by omega)]
    exact ⟨⟨u.highQ _ (by omega) h,by omega⟩,by omega⟩
  have hold (j) (h : j≤t) (v : 1≤j) : R (2*a+k+j) ↔ j≠i := by
    rw [Nat.add_assoc,d _ (by omega)];omega
  have base (j) (b : 1≤j) (h : j≤m) :
      joint a k R j=⟨ink R (3*a+j),true,false,ink R (2*a+k+j)⟩ := by
    rw [joint,onB.mpr ((d _ (by omega)).mpr (by omega))]
    have dark : ¬R (3*a+k+j) := by rw [Nat.add_assoc,q _ (by omega)];omega
    rw [offB.mpr dark]
  have capPair (j) (b : t<j) (h : j≤m) : joint a k R j=lost true := by
    rw [base _ (by omega) h,onB.mpr ((q _ (by omega)).mpr ⟨u.highQ _ (by omega) (by omega),by omega⟩)]
    have dark : ¬R (2*a+k+j) := by rw [Nat.add_assoc,d _ (by omega)];omega
    rw [offB.mpr dark];rfl
  have pen : joint a k R (t)=crown true := by
    rw [base _ (by omega) (by omega),onB.mpr ((q _ (by omega)).mpr ⟨u.highQ _ (by omega) (by omega),by omega⟩),
      onB.mpr ((hold _ (by omega) (by omega)).mpr (by omega))];rfl
  have p : lo a R (t-1)=lo a P (t-1) := by
    apply holeEq;intro z b h;rw [q _ (by omega)];apply and_iff_left;omega
  have val : Loss a c off R := by
    obtain ⟨n,r'⟩ : ∃ n, 3+2*n+3=m := ⟨(m-6)/2,by omega⟩
    apply (transfer s f cap tip' edge (s':=9) (d:=13) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) r').mpr
    obtain ⟨w,hw⟩ : ∃ w, 4+2*w=t := ⟨(t-4)/2,by omega⟩
    have clear : ∀ j, 4+2*w<j → j≤3+2*n+3 → joint a k R j=lost true :=
      fun _ l r=>capPair _ (by omega) (by omega)
    have pen' : joint a k R (4+2*w)=Profile.first := by rw [hw];exact pen
    rw [clip n w (by simp) (by omega) clear (.inr (.inl pen')),pen']
    refine markRead w (i:=i) ?_ ?_ (fun _ d h=>hold _ (by omega) d) ?_ l
    · rw [show 3+2*w=t-1 by omega,p,u.weight _ (by omega) (by omega),gapU,ite_eq_left (by omega)]
      decide +kernel
    · intro z b h;rw [base _ b (by omega)]
      cases ink R (3*a+z) <;> cases ink R (2*a+k+z) <;> decide
    rw [base _ (by omega) (by omega),onB.mpr ((hold _ (by omega) (by omega)).mpr (by omega)),
      offB.mpr (fun h=>u.noQ s h.1.1)];rfl
  exact ⟨2*a+k,⟨(u.d _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    val⟩
theorem Garden.zero (s : Bounds a c k m) (u : Garden a c k m b g h t P) :
    goodAt a c off (cut a c P (3*a)) (a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.odd;have :=s.e
  have :=u.l;have :=u.ge;have :=u.le;have :=u.top;have :=u.hE;have :=u.tE;have :=u.gO
  have g (z) (b : 2*a≤z) (h : z<3*a) :
      cut a c P (3*a) z ↔ z<2*a+k+t+1 := by
    rw [show z=2*a+(z-2*a) by omega,cut,u.d _ (by omega)];unfold D;omega
  have d := (g (2*a) (by omega) (by omega)).mpr (by omega)
  have p := (g (2*a+k+t) (by omega) (by omega)).mpr (by omega)
  have f : ¬cut a c P (3*a) (3*a) := fun q=>q.2 (.inl rfl)
  exact by
    refine Relay.generator s.toSize (u.f.keep s.toSize (by omega)) (d:=false) (e:=false)
      ?_ ?_ ?_ (by rw [bit0 f];decide)
    · intro y i h _ e
      have w : y=2*a := by
        by_cases z : 2*a<y
        · exact False.elim (e _ (by omega) z d)
        omega
      simp;omega
    · intro y i h py e
      have := (g _ (by omega) h).mp py
      have w : y=2*a+k+t := by
        by_cases z : y<2*a+k+t
        · exact False.elim (e _ z (by omega) p)
        omega
      simp;omega
    refine ⟨by omega,by omega,?_,?_,?_⟩
    · rw [Rim.popAdd _ (j:=2*a+k+t+1) (by omega) (by omega), pop0 (l:=2*a+k+t+1) (by
        intro z b h pz;have := (g _ (by omega) h).mp pz;omega),
        popfull (fun y i h=>(g y (by omega) (by omega)).mpr h)]
      omega
    · rw [Nat.add_zero,popSingle (Nat.le_refl _) (by omega : 2*a<2*a+1) d
        (by intro;intros;omega)]
      rfl
    rw [pop0 (by intros;omega)]
    rfl

#print axioms Garden.mark
#print axioms Garden.zero

end Croft
end
end Screen.DuoPass.FifthHigh



