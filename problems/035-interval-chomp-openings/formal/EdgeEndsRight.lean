import EdgeEndsNarrow
namespace EdgeEnds
open Interval Rim EdgePass
open Rim.EdgeFinish
noncomputable section
set_option maxHeartbeats 1000000
variable {a c x y t m : Nat} {P Q : Board} {I : Mark}

variable {j : Nat}

theorem rightGood (s : Size a c) (w : Strips a c) (u : Shut a c P) (f : Floor a c P)
    (al : AllLow a c P) (b : Below a c (2*a+2) P) (h : edge a P=2)
    (g : Gap a c (a+3) j P) (r : a+3<j) (k : j<a+c+1)
    (lo : ∀ y, a+c+2≤y → y<2*a+2 → P y) : Good a c P := by
  have := s.width; have := s.offset; have := s.odd; have := s.even
  have ev : pop P (a+c+2) (2*a+2)=2*a+2-(a+c+2) := popfull lo
  have v := makeShelf s u f al b (.inr h) g (by omega) r k (by omega) (by omega)
  have pa : P a := by
    have := proper P (a+1); unfold edge at h; rcases digit P a with ⟨_,q⟩|⟨_,_⟩
    · exact q
    omega
  have t := v.mn.toe0; have z := v.z; have p0 := lo (a+c+2) (by omega) (by omega)
  refine Play.all (safeN s f v.n) ?_
  suffices ∀ x, P x → Return a c (fun _ => False) (cut a c P x) by
    intro x p
    rcases this x p with y|⟨_,q,j|j⟩
    · exact .exit y
    · exact False.elim j
    exact .pick q j
  intro x p
  refine v.answer s w p ?_ ?_
  · rintro ⟨l,i⟩
    have e := lessEdge s ⟨l,i⟩ p
    have v' := v.toRack.high s l
    have z' : Z a c (cut a c P x)=Z a c P := cPop (by omega) (by omega)
    by_cases d : x=a
    · subst x
      apply solved p0 (by unfold D; omega)
      have b' : Below a c (2*a) (duo a c P a (a+c+2)) := by
        intro y q; have m := b _ q.1.1; have h := q.1.2; unfold D at h; unfold plain at m ⊢; omega
      have ev' : pop (cut a c P a) (a+c+2) (2*a)=2*a-(a+c+2) :=
        popfull (fun y i j => survives (lo y i (by omega)) (by omega) (by omega))
      have ev'' : pop (duo a c P a (a+c+2)) (a+c+2) (2*a)+1=pop (cut a c P a) (a+c+2) (2*a) :=
        dPop (by omega) (by omega) (by omega) (survives p0 (by omega) (by omega))
      refine (baseSupport s w).three (v'.shut.after s _) (v'.toFloor.after s (lowerFlag s (by omega) (by omega)))
        ((al.high s (by omega)).high s (by omega)) b' ?_ ?_ ?_ (by omega)
      · unfold duo; rw [sameEdge s (by omega) (by unfold rim; omega)]; omega
      · unfold duo; rw [sameToe s (by omega) (by omega),sameToe s (by omega) (by omega)]; exact t
      rw [show Z a c (duo a c P a (a+c+2))=Z a c (cut a c P a) from cPop (by omega) (by omega)]; omega
    apply solved pa (by unfold D; omega)
    have q : cut a c P x a := survives pa (by omega) (by omega)
    have eh := lessEdge s (show rim a a by unfold rim; omega) q
    have eq : ∀ y, a+c+2≤y → y<2*a → duo a c P x a y := by
      intro y i j; rw [duo_eq]; exact ⟨lo y i (by omega),by unfold Gone D; omega⟩
    refine narrowAt s w (v'.shut.after s _) (v'.toFloor.after s (lowerFlag s (by omega) (by omega)))
      ((al.high s (by omega)).high s (by omega)) ?_ (by unfold duo; omega) ?_ r k
      (by rw [popfull eq]; omega) (fun _ => eq)
    · intro y q; have m := b _ q.1.1; have h := q.2; unfold D at h; unfold plain at m ⊢; omega
    intro y i j; rw [duo_eq,g y i j]; unfold Gone D; omega
  intro eq; subst x
  apply solved p0 (by unfold D; omega)
  obtain ⟨q,a',e,z'⟩ := v.pair s (by omega) (by omega) p (by omega) (by omega) p0
  have gap : ∀ y, a+2≤y → y<a+c+1 → (duo a c P (a+3) (a+c+2) y ↔ a+4≤y ∧ y≠j) := by
    intro y i j; rw [duo_eq,g _ i j]; unfold Gone D; omega
  by_cases j' : j=a+4
  · exact firstGood s w ⟨q,by omega,by omega,.inr ⟨a',a+5,
      ⟨by omega,by omega,(gap _ (by omega) (by omega)).mpr (by omega),
      fun y i k p => by have := (gap y i (by omega)).mp p; omega⟩,by omega⟩⟩
  have eq' : ∀ y, a+c+2≤y → y<2*a+2 → (duo a c P (a+3) (a+c+2) y ↔ y≠a+c+2) := by
    intro y i j; rw [duo_eq,and_iff_right (lo y i j)]; unfold Gone D; omega
  apply fourGood s w
  refine ⟨q,a',by omega,⟨by omega,by omega,(gap _ (by omega) (by omega)).mpr (by omega),
    fun y i k p => by have := (gap y i (by omega)).mp p; omega⟩,by omega,?_,
    fun _ _ _ => (eq' _ (by omega) (by omega)).mpr (by omega)⟩
  have e' : pop (duo a c P (a+3) (a+c+2)) (a+c+2) (2*a+6-c)+1=pop P (a+c+2) (2*a+6-c) :=
    popDrop (by omega) (by omega) p0 (by
      intro y i j; rw [eq' _ i (by omega),and_iff_right (lo _ i (by omega))])
  have m : pop P (a+c+2) (2*a+6-c)=2*a+6-c-(a+c+2) := popfull (fun y i j => lo y i (by omega))
  omega

#print axioms rightGood
end
end EdgeEnds
