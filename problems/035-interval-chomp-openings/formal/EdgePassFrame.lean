import EdgePassCommon
namespace EdgePass
open Interval Rim
noncomputable section
variable {a c x y : Nat} {P : Board}

structure Frame (a c : Nat) (P : Board) : Prop extends Floor a c P where
  shut : Shut a c P
  n : N c P%2=0
  o : O a c P%2=1
  h : edge a P=2
  z : Z a c P%2=1
  t : toe a P=1

theorem Frame.safe (s : Size a c) (u : Frame a c P) : ¬mark a c P := by
  rintro (k|⟨_,v⟩)
  · exact k (u.toFloor.quiet s)
  have := u.z; omega

theorem Frame.pinExit {I : Mark} (s : Size a c) (u : Frame a c P) (p : P x)
    (v : pin a x) : Return a c I (cut a c P x) := by
  rcases v with l|⟨l,r⟩
  · have := u.n; have := u.toFloor.sum
    exact lowTip s l p (by omega)
  exact .inl (.inl (pinQ s u.toFloor l r (.inl u.t)))

theorem Frame.pair (u : Frame a c P) : P a ∧ P (a+1) := by
  have e := u.h; unfold edge at e
  rcases digit P a with ⟨_,p⟩|⟨_,_⟩ <;> rcases digit P (a+1) with ⟨_,q⟩|⟨_,_⟩ <;>
    first | exact ⟨p,q⟩ | omega

theorem Frame.stay (s : Size a c) (u : Frame a c P) (l : a+c+1≤x) :
    Frame a c (cut a c P x) := by
  have := s.width; have := s.offset
  refine ⟨u.toFloor.after s (lowerFlag s (by omega) (by omega)),u.shut.after s x,?_,?_,?_,?_,?_⟩
  · unfold N; rw [cPop (by omega) (by omega)]; exact u.n
  · rw [stayO s (by omega)]; exact u.o
  · rw [sameEdge s (by omega) (by unfold rim; omega),u.h]
  · unfold Z; rw [cPop (by omega) (by omega)]; exact u.z
  rw [sameToe s (by omega) (by omega),u.t]

theorem Frame.two (s : Size a c) (u : Frame a c P)
    (v : low a c x ∧ low a c y ∨ (a+3≤x ∧ x<a+c+1) ∧ (a+3≤y ∧ y<a+c+1))
    (p : P x) (q : cut a c P x y) : Frame a c (duo a c P x y) := by
  have := s.width; have := s.offset
  unfold low at v
  unfold duo
  refine ⟨(u.toFloor.after s (lowerFlag s (by omega) (by omega))).after s
    (lowerFlag s (by omega) (by omega)), (u.shut.after s x).after s y,?_,?_,?_,?_,?_⟩
  · unfold N; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact u.n
  · rcases v with ⟨⟨i,j⟩,⟨k,l⟩⟩|g
    · have h := dPop (a:=a) (c:=c) (by omega) i j p
      have b := dPop (a:=a) (c:=c) (by omega) k l q
      have o := u.o; unfold O at o ⊢; omega
    rw [stayO s (by omega),stayO s (by omega)]; exact u.o
  · rw [sameEdge s (by omega) (by unfold rim; omega),sameEdge s (by omega) (by unfold rim; omega),u.h]
  · rcases v with g|⟨⟨i,j⟩,⟨k,l⟩⟩
    · unfold Z; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact u.z
    have h := dPop (a:=a) (c:=c) (l:=a+2) (by omega) (by omega) j p
    have b := dPop (a:=a) (c:=c) (l:=a+2) (by omega) (by omega) l q
    have z := u.z; unfold Z at z ⊢; omega
  rw [sameToe s (by omega) (by omega),sameToe s (by omega) (by omega),u.t]

theorem Frame.ordinary {I : Mark} (s : Size a c) (u : Frame a c P) (l : 3≤x) (r : x<c+1) (p : P x)
    (zone : ∀ t, duo a c P x a t → plain a c t) : Return a c I (cut a c P x) := by
  have := s.width; have := s.offset
  have b := u.toFloor.after s (x:=x) (lowerFlag s l (by omega))
  have n' := nStep s l r p; have := u.n
  by_cases k : Z a c (cut a c P x)%2=0
  · left; right; rw [b.sum]; omega
  have q := survives (a:=a) (c:=c) (x:=x) u.pair.1 (by omega) (by omega)
  have g := lessEdge s ⟨Nat.le_refl _,by omega⟩ q
  rw [sameEdge (x:=x) s (by omega) (by unfold rim; omega),u.h] at g
  refine .inr ⟨_,q,.inr (ground s ⟨⟨b.after s (lowerFlag s (by omega) (by omega)),zone⟩,
      .four ?_ ?_ (by omega) ?_ ?_⟩)⟩
  · unfold N; rw [cPop (by omega) (by omega)]; change N c (cut a c P x)%2=1; omega
  · rw [stayO s (by omega)]; unfold O; rw [cPop (by omega) (by omega)]; exact u.o
  · unfold Z; rw [cPop (by omega) (by omega)]; change Z a c (cut a c P x)%2=1; omega
  rw [sameToe s (by omega) (by omega),sameToe s (by omega) (by omega),u.t]

theorem Frame.returnB (s : Size a c) (u : Frame a c P) (l : a≤x) (r : x<a+c+1) (p : P x)
    (k : low a c y) (q : cut a c P x y) (zone : ∀ w, duo a c P x y w → plain a c w) :
    Good a c (duo a c P x y) := by
  have := s.width; have := s.offset
  obtain ⟨i,j⟩ := k
  have g := dPop (a:=a) (c:=c) (by omega) i j q
  have o := u.o; unfold O at o
  have h := u.h; have z := u.z
  unfold duo
  refine common s ⟨(u.toFloor.after s (lowerFlag s (by omega) (by omega))).after s
    (lowerFlag s (by omega) (by omega)),(u.shut.after s x).after s y,fun _ b => .inl (zone _ b),?_,?_,?_,?_,?_⟩
  · unfold N; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact u.n
  · rw [cPop (x:=x) (by omega) (by omega)] at g; unfold O; omega
  · have v : jCount a c (duo a c P x y)=0 := by
      apply pop0; intro t i' j' p'; have e := zone _ p'; unfold plain at e; omega
    exact v ▸ (by decide : 0%2=0)
  · rw [sameEdge s (by omega) (by unfold rim; omega)]
    by_cases m : x<a+2
    · have := lessEdge s ⟨l,m⟩ p; omega
    rw [sameEdge s (by omega) (by unfold rim; omega)]; omega
  rw [sameEdge s (by omega) (by unfold rim; omega)]
  unfold Z at z ⊢; rw [cPop (by omega) (by omega)]
  by_cases m : x<a+2
  · have := lessEdge s ⟨l,m⟩ p; rw [cPop (by omega) (by omega)]; omega
  have := dPop (a:=a) (c:=c) (l:=a+2) (by omega) (by omega) r p
  rw [sameEdge s (by omega) (by unfold rim; omega)]; omega

end
end EdgePass
