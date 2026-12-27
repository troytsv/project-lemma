import EdgeFifthQEasy
namespace Screen.DuoPass.EdgeFifth
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem Last.clear (s : Bounds a c k m) (p : Last a c k m P) (v : P x)
    (skip : x≠3*a+(k+m-1))
    (ex : ∃ z, 4*a+k+2≤z ∧ z<5*a-1 ∧ ¬D a c x z) :
    ∃ y, cut a c P x y ∧
      (∀ z, 4*a+k+2≤z → z<5*a-1 → D a c x z ∨ D a c y z) ∧
      Loss a c off (Interval.duo a c P x y) := by
  have := s.sum; have := s.w; have := s.offset; have := s.l; have :=s.e
  obtain ⟨z,j,b,d⟩:=ex
  have :=p.cap _ v
  unfold D at d
  by_cases low : x<3*a
  · obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a+k≤x)
    exact north s p.f p.q p.cap r (by omega) (by omega)
  by_cases base : x=3*a
  · subst x
    have f : Room a c (3*a+1) P := by
      refine ⟨p.f.toReady,?_⟩
      intro y b t
      by_cases j : y=3*a
      · rwa [j]
      exact p.f.haveAt _ b (by omega)
    have g := CoastPass.zero s.toSize s.e f (by omega)
    exact ⟨_,g.2.1,fun _ _ _ => Or.inr (by unfold D;omega),g.2.2⟩
  by_cases a0 : x=4*a
  · subst x
    exact ⟨3*a+(m+1),⟨(p.q _ (by omega)).mpr ⟨by omega,by omega,.inr v⟩,by unfold D;omega⟩,
      fun _ _ _=>.inr (by unfold D;omega),p.zeroA s v⟩
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  have g :=(p.q _ (by omega)).mp v
  by_cases e : P (4*a) ∧ i<m-1 ∧ i%2=1
  · exact ⟨3*a+(k+i+1),⟨(p.q _ (by omega)).mpr ⟨by omega,by omega,.inr e.1⟩,by unfold D;omega⟩,
      fun _ _ _=>by unfold D;omega,p.odd s e.1 (by omega) (by omega) e.2.2⟩
  refine ⟨3*a+(m-1),⟨(p.q _ (by omega)).mpr ⟨by omega,by omega,.inl (by omega)⟩,by unfold D;omega⟩,
    fun _ _ _=>.inr (by unfold D;omega),p.easy s (by omega) (by omega) (by omega) ?_⟩
  intro h q
  have t : i%2≠1 := fun a=>e ⟨h,q,a⟩
  omega

theorem Last.reduced (s : Bounds a c k m) (p : Last a c k m P) (b : ¬P (4*a))
    (w : inside (4*a+k+2) (5*a-1) W) (e : pop W (4*a+k+2) (5*a-1)%2=0) :
    Loss a c off (augment P W) := by
  have :=s.sum;have :=s.w;have :=s.offset;have :=s.l
  apply positive (fun i g=>by have :=p.cap _ g;omega) (by omega) w e (p.loss s)
  intro x v ex
  apply p.clear s v _ ex
  intro h;subst x
  exact b (((p.q _ (by omega)).mp v).2.2.resolve_left (by omega))

#print axioms Last.clear
#print axioms Last.reduced
end
end Screen.DuoPass.EdgeFifth
