import TiltLastShed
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



theorem Shed.zero (s : Bounds a c k m) (u : Shed a c k m P) :
    Clear a c k P (3*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.odd;have :=s.e
  have g (z) (b : 2*a≤z) (h : z<3*a) :
      cut a c P (3*a) z ↔ z<3*a-2 := by
    rw [show z=2*a+(z-2*a) by omega,cut,u.d _ (by omega)];unfold D;omega
  have d := (g (2*a) (by omega) (by omega)).mpr (by omega)
  have p := (g (3*a-3) (by omega) (by omega)).mpr (by omega)
  have f : ¬cut a c P (3*a) (3*a) := fun q=>q.2 (.inl rfl)
  have t : goodAt a c off (cut a c P (3*a)) (a+1) := by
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
      have w : y=3*a-3 := by
        by_cases z : y<3*a-3
        · exact False.elim (e _ z (by omega) p)
        omega
      simp;omega
    refine ⟨by omega,by omega,?_,?_,?_⟩
    · rw [Rim.popAdd _ (j:=3*a-2) (by omega) (by omega), pop0 (l:=3*a-2) (by
        intro z b h pz;have := (g _ (by omega) h).mp pz;omega),
        popfull (fun y i h=>(g y (by omega) (by omega)).mpr h)]
      omega
    · rw [Nat.add_zero,popSingle (Nat.le_refl _) (by omega : 2*a<2*a+1) d
        (by intro;intros;omega)]
      rfl
    rw [pop0 (by intros;omega)]
    rfl
  exact ⟨_,t.1,fun _ _ _ => .inr (by unfold D; omega),t.2⟩

theorem Shed.post (s : Bounds a c k m) (u : Shed a c k m P)
    (p : P (3*a+i)) (range : (1≤i ∧ i<m-2) ∨ (k<i ∧ i≤k+m)) :
    Clear a c k P (3*a+i) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R := duo a c P (3*a+i) (3*a+(m+1))
  have eq (z) (b : z<4*a) : R z ↔ P z ∧ z≠3*a+i ∧ z≠3*a+(m+1) := by
    unfold R;rw [duo_eq];apply and_congr_right;intro;unfold Gone D;omega
  have g : Deck a c k m R := by
    refine ⟨(u.f.keep s.toSize (by omega : 2*a≤3*a+i)).keep s.toSize (by omega),
      fun _ p => u.cap _ p.1.1,?_,fun q=>u.one q.1.1,?_,?_,fun _ l r h=>u.gone _ l r h.1.1⟩
    · rw [eq _ (by omega)];exact ⟨u.q,by omega,by omega⟩
    · intro z b;rw [eq _ (by omega),u.d _ b];omega
    intro z b r;rw [eq _ (by omega)]
    exact ⟨u.tail _ b r,by omega,by omega⟩
  have q : (lo a R m+hi a k R m)%2=0 := by
    have :=u.low;have :=u.high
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
    fun _ _ _ => .inr (by unfold D;omega),g.drop s true ?_ q⟩
  intro z b d
  change R (3*a+z) ↔ _
  rw [eq _ (by omega),and_iff_right (u.mid _ b d)]
  simp;omega

theorem Shed.carry (s : Bounds a c k m) (u : Shed a c k m P)
    (last : Clear a c k P (3*a-3)) (h : inside (4*a+k+1) (5*a-2) Q)
    (e : pop Q (4*a+k+1) (5*a-2)%2=0) :
    Loss a c off (augment P Q) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have b := u.toDeck.drop s false (fun i l r=>iff_of_true (u.mid _ l r) (.inl rfl))
    (show (lo a P m+hi a k P m)%2=1 by have :=u.low;have :=u.high;omega)
  refine positive (fun _ p => by have :=u.cap _ p;omega) (by omega) h e b ?_
  intro x p y
  obtain ⟨z,l,r,d⟩ := y
  have q : Clear a c k P x := by
    have :=u.cap _ p;unfold D at d
    by_cases w : x<3*a
    · have t : x=2*a+(x-2*a) := by omega
      have g :=(u.d (x-2*a) (by omega)).mp (by rwa [←t])
      by_cases a₀ : x=3*a-3
      · rwa [a₀]
      rw [show x=2*a+(k+(x-(2*a+k))) by omega]
      exact u.mark s (by omega) (by omega)
    by_cases w : x=3*a
    · rw [w];exact u.zero s
    rw [show x=3*a+(x-3*a) by omega] at p ⊢
    exact u.post s p (by omega)
  obtain ⟨y,v,g,h⟩ := q
  exact ⟨y,v,fun _ l r=>g _ l (by omega),h⟩
#print axioms Shed.carry

end Tilt
end
end Screen.DuoPass.FifthHigh

