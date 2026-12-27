import EdgeEndsStart
namespace EdgeEnds
open Interval Rim EdgePass
open Rim.EdgeFinish
noncomputable section
set_option maxHeartbeats 1000000
variable {a c x y t m : Nat} {P Q : Board} {I : Mark}

theorem StartB.cap (s : Size a c) (u : StartB a c v P) :
    Below a c (a+v) (cut a c P (a+c+1)) := by
  have := s.width; have := s.offset; have := u.side
  intro y p; have j := u.bound _ p.1; have k := p.2; unfold D at k
  have h := ((u.exactB _ (by omega)).mp p.1).1; unfold initial hole at h; unfold plain; omega

theorem StartB.ePair (s : Size a c) (w : Strips a c) (u : StartB a c v P)
    (l : a+c+2≤x) (r : x<a+v) (p : P x) :
    Good a c (duo a c P (a+c+1) x) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have := u.side
  have b := u.present s (x:=a+c+1) (by omega) (by omega) (by omega)
  have q : cut a c P (a+c+1) x := survives p (by omega) (by omega)
  have oe : pop (cut a c P (a+c+1)) (a+c+2) (a+v)=a+v-(a+c+2) :=
    popfull fun z i j => survives (u.present s (by omega) j (by omega)) (by omega) (by omega)
  have e : pop (duo a c P (a+c+1) x) (a+c+2) (a+v)+1=pop (cut a c P (a+c+1)) (a+c+2) (a+v) :=
    dPop (by omega) l r q
  have z := cntZ (by omega) (by omega) b p q.2
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at z
  obtain ⟨eh,et⟩ := sameHeads (P:=P) (x:=a+c+1) (y:=x) s (by omega) (by omega) (by omega) (by omega)
  have al : AllLow a c (duo a c P (a+c+1) x) := ((u.al s).high s (by omega)).high s (by omega)
  have d := rack s ((u.shut.after s _).after s _) (floorD s u.toFloor (by omega) (by omega)
    (by omega) (by omega)) al ((u.cap s).after x)
  rcases u.mask s with ⟨k,h,t,z',_⟩|⟨k,h,t,z',mn⟩
  · exact secondGood s w ⟨⟨d,by omega⟩,al,by omega,by omega,by omega,by omega⟩
  have m := preserveMin s (preserveMin s (x:=a+c+1) mn (by omega) (by omega)) (x:=x)
    (by omega) (by omega)
  rw [show a+v=2*a+2 by omega] at e oe
  exact firstGood s w ⟨⟨⟨d.toFloor,d.shut,d.zone.enlarge (by omega),d.n,d.o⟩,by omega⟩,
    by omega,by omega,.inr ⟨al,_,m,by omega⟩⟩

theorem StartB.reg (s : Size a c) (w : Strips a c) (b : Support a c) (u : StartB a c v P)
    (l : a+3≤x) (r : x<a+c+1) (p : P x) (ex : v=a ∨ a+3<x) :
    Good a c (duo a c P x (a+c+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have := u.side
  have q := u.present s (x:=a+c+1) (by omega) (by omega) (by omega)
  have d : ¬D a c x (a+c+1) := by unfold D; omega
  have z := cntZ (by omega) (by omega) p q d
  rw [ite_eq_left (by omega),ite_eq_right (by omega)] at z
  obtain ⟨eh,et⟩ := sameHeads (P:=P) (x:=x) (y:=a+c+1) s (by omega) (by omega) (by omega) (by omega)
  have al : AllLow a c (duo a c P x (a+c+1)) := ((u.al s).high s (by omega)).high s (by omega)
  have f := floorD (x:=x) (y:=a+c+1) s u.toFloor (by omega) (by omega) (by omega) (by omega)
  have z' : Below a c (a+v) (duo a c P x (a+c+1)) := by rw [swapped]; exact (u.cap s).after x
  have e : ∀ y, a+c+2≤y → y<a+v → duo a c P x (a+c+1) y := by
    intro y i j; rw [duo_eq]; exact ⟨u.present s (by omega) j (by omega),by unfold Gone D; omega⟩
  rcases u.mask s with ⟨k,h,t,j,n⟩|⟨k,h,t,j,mn⟩
  · rw [show a+v=2*a by omega] at z' e
    exact b.leftGap ((u.shut.after s _).after s _) f al z' (fun m => n m.1.1)
      ((duo_eq ..).mpr ⟨u.present s (by omega) (by omega) (by omega),by unfold Gone D; omega⟩)
      (by omega) (by omega) e
  rw [show a+v=2*a+2 by omega] at z' e
  refine rightGood s w ((u.shut.after s _).after s _) f al z' (by omega) ?_ (by omega) r e
  intro y i j; rw [duo_eq,u.exactB _ (by omega)]; unfold Gone D initial hole; omega

theorem StartB.early (s : Size a c) (w : Strips a c) (u : StartB a c v P)
    (l : a≤x) (r : x≤a+2 ∨ v=a+2 ∧ x=a+3) (p : P x) :
    Good a c (duo a c P x (c+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have := u.side
  have al := u.al s
  have q := al (c+1) (by omega)
  have d : ¬D a c x (c+1) := by unfold D; omega
  have z := cntZ (by omega) (by omega) p q d
  rw [ite_eq_right (by omega : ¬(a+2≤c+1 ∧ c+1<a+c+1))] at z
  have nn := cntN s p q d; have oo := cntO s p q d
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at nn
  rw [ite_eq_right (by omega),ite_eq_left (by omega)] at oo
  obtain ⟨n,o⟩ := fullNO s al
  have ne := ((u.exactB x (by omega)).mp p).2
  have f : Deck a c (duo a c P x (c+1)) := by
    refine ⟨floorD s u.toFloor (by omega) (by omega) (by omega) (by omega),?_⟩
    intro y t; have h := u.bound _ t.1.1; have i := t.2; unfold D at i
    have k := ((u.exactB _ (by omega)).mp t.1.1).1; unfold initial hole at k; omega
  have b := (u.shut.after s x).after s (c+1)
  have eh : edge a (duo a c P x (c+1))=edge a (cut a c P x) :=
    sameEdge s (by omega) (by unfold rim; omega)
  have et : toe a (duo a c P x (c+1))=toe a (cut a c P x) := sameToe s (by omega) (by omega)
  by_cases i : x=a+3
  · have h1 := sameEdge (x:=x) (P:=P) s (by omega) (by unfold rim; omega)
    have h2 : edge a P=2 ∧ Z a c P=c-2 := by have k := u.mask s; omega
    rw [ite_eq_left (by omega)] at z
    have mn : MinZ a c (a+4) (duo a c P x (c+1)) := by
      refine ⟨by omega,by omega,(duo_eq ..).mpr ⟨u.present s (by omega) (by omega) (by omega),
        by unfold Gone D; omega⟩,?_⟩
      intro y j k t; have g := ((u.exactB y (by omega)).mp t.1.1).2
      have m := t.1.2; unfold D at m; omega
    exact eight s w ⟨b,f,mn,by omega,by omega,by omega,by omega⟩
  have step : edge a (duo a c P x (c+1))=1 ∧ toe a (duo a c P x (c+1))=0 ∧
      Z a c (duo a c P x (c+1))%2=0 ∨ edge a (duo a c P x (c+1))=0 ∧
      toe a (duo a c P x (c+1))=1 ∧ Z a c (duo a c P x (c+1))%2=1 := by
    have mask := u.mask s
    by_cases j : x=a+2
    · have h := sameEdge (x:=x) (P:=P) s (by omega) (by unfold rim; omega)
      subst x; rw [goneToe s] at et; rw [ite_eq_left (by omega)] at z; omega
    have h := lessEdge s (show rim a x by unfold rim; omega) p
    have t := sameToe (x:=x) (P:=P) s (by omega) (by omega)
    rw [ite_eq_right (by omega)] at z; omega
  rcases step with ⟨h,t,k⟩|⟨h,t,k⟩
  · exact seven s w ⟨b,f.rangeOK,(front7 _).mpr f.three,by omega,by omega,
      .inl ⟨maskNormal s f.toFloor h t,k⟩⟩
  exact emptyToe s w ⟨b,f,t,h,by omega,by omega,k⟩

#print axioms StartB.ePair
#print axioms StartB.reg
#print axioms StartB.early
end
end EdgeEnds
