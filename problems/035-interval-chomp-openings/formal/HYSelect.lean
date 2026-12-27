import HYRight
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

theorem chooseB (g : Frame a c r d) (s : YField a c r d P) (z : calm a r d P)
    (e : bs a P 0 a%2=1) :
    ∃ x, x<a ∧ T a P x ∧ calm a r d (cut a c P (a+x)) ∧ safe a c r (cut a c P (a+x)) := by
  have b := splitB (P:=P) g
  by_cases v : T a P (a-3) ∧ left a P (c-4)%2=1
  · by_cases q : high a r P%2=0
    · exact rightOdd g s z v.1 v.2 q
    obtain ⟨x,h,p,w⟩ := leftPoint g (Or.inr v.2)
    exact ⟨x,Nat.lt_of_lt_of_le h g.wide,p,leftRemove g s z h p w (.inr v.2)
      (.inr (.inl (by omega)))⟩
  have u : ¬T a P (a-3) ∨ left a P (c-4)%2=0 := by
    by_cases o : T a P (a-3)
    · exact .inr (by have k : left a P (c-4)%2≠1 := fun t => v ⟨o,t⟩; omega)
    exact .inl o
  by_cases q : high a r P%2=1
  · obtain ⟨x,l,h,p,w⟩ := popMin (show pop (T a P) r a≠0 by unfold high at q; omega)
    exact ⟨x,h,p,rightStart g s z l h p w q u⟩
  have l : low a r P%2=1 := by omega
  obtain ⟨x,h,p,w⟩ := leftPoint g (Or.inl l)
  exact ⟨x,Nat.lt_of_lt_of_le h g.wide,p,leftRemove g s z h p w (.inl l)
    (u.imp_right Or.inr)⟩

theorem dropB (u : x<a) (p : T a P x) :
    bs a (cut a c P (a+x)) 0 a+1=bs a P 0 a :=
  popDrop (Nat.zero_le _) u p (fun _ _ w => topMove u w)

theorem changeC (u : x<a) (p : C a P x) :
    cs a (cut a c P (2*a+x)) 0 a+1=cs a P 0 a := by
  apply popDrop (Nat.zero_le _) u p
  intro y _ h
  unfold C cut; exact and_congr_right fun _ => by unfold D; omega

theorem skipC (v : 2*a≤x) (h : i<a) :
    T a (cut a c P x) i ↔ T a P i := before (by omega)

theorem keepB (v : 2*a≤x) :
    bs a (cut a c P x) 0 a=bs a P 0 a :=
  popEq (fun _ _ h=>skipC v h)

theorem repairB (g : Frame a c r d) (s : YField a c r d P) (z : calm a r d P)
    (e : bs a P 0 a%2=1) :
    ∃ x, a≤x ∧ P x ∧ soft a c r d (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  by_cases v : ∃ j, 2*a≤j ∧ P j
  · obtain ⟨j,l,p⟩ := v
    have b := s.anchor g j l p (i:=c-1) (by omega) (by omega)
    have t := s.anchor g j l p (i:=c-2) (by omega) (by omega)
    refine ⟨a+(c-1),by omega,b.1,by have := dropB (c:=c) (by omega) b.1; omega,?_,?_,
      .inr (.inr (.inr ((topMove (by omega) (by omega)).mpr ⟨t.1,by omega⟩)))⟩
    · unfold cs; rw [pop0 (by
        intro i _ _ q; exact q.2 (s.anchor g _ (by omega) q.1 (by omega) (by omega)).2)]
    intro i hi w
    have m := shortPair g (s.stay g (by omega)) w.1
    exact quietB g z (by omega) w.1 hi (by omega) (by omega) w
  obtain ⟨x,h,p,q,k⟩ := chooseB g s z e
  refine ⟨a+x,by omega,p,by have := dropB (c:=c) h p; omega,?_,q,k⟩
  unfold cs; rw [pop0 (fun i _ _ w => v ⟨_,by omega,w.1⟩)]

theorem repairC (g : Frame a c r d) (s : YField a c r d P) (z : calm a r d P)
    (b : bs a P 0 a%2=0) (e : cs a P 0 a%2=1) :
    ∃ x, a≤x ∧ P x ∧ soft a c r d (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  obtain ⟨x,_,h,p⟩ := popPoint (show pop (C a P) 0 a≠0 by unfold cs at e; omega)
  have t := s.anchor g (2*a+x) (by omega) p (i:=c-2) (by omega) (by omega)
  exact ⟨2*a+x,by omega,p,by rw [keepB (by omega)]; exact b,
    by have := changeC (c:=c) h p; omega,sameB g z (fun _ k=>skipC (by omega) k),
    .inr (.inr (.inr ((skipC (by omega) (by omega)).mpr t.1)))⟩

end
end EvenH
