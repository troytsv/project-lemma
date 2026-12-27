import EdgePassFrame
namespace EdgePass
open Interval Rim
noncomputable section
variable {a c x y : Nat} {P : Board}

structure Layer (a c : Nat) (P : Board) : Prop extends Frame a c P where
  zone : ∀ x, P x → plain a c x ∨ Jay a c x ∨ High a c x
  sep : ∀ x y, Jay a c x → P x → High a c y → P y → x+a+1<y+c

structure Six (a c : Nat) (P : Board) : Prop extends Layer a c P where
  j : jCount a c P%2=0
  e : hCount a c P%2=0

theorem Layer.after (u : Layer a c P) (f : Frame a c (duo a c P x y)) :
    Layer a c (duo a c P x y) :=
  ⟨f,fun _ p => u.zone _ p.1.1,fun _ _ i p j q => u.sep _ _ i p.1.1 j q.1.1⟩

theorem Layer.answerA {I : Mark} (s : Size a c) (u : Layer a c P) (l : 3≤x) (r : x<c+1)
    (p : P x) : Return a c I (cut a c P x) := by
  have := s.width; have := s.offset
  apply u.toFrame.ordinary s l r p
  intro t h
  rcases u.zone t h.1.1 with b|b|b
  · exact b
  · unfold Jay at b; exact False.elim (h.1.2 (by unfold D; omega))
  unfold High at b; exact False.elim (h.2 (by unfold D; omega))

theorem Layer.answerB {I : Mark} (s : Size a c) (u : Layer a c P) (l : a≤x) (r : x<a+c+1)
    (p : P x) (g : hCount a c (cut a c P x)=0) : Return a c I (cut a c P x) := by
  have := s.width; have := s.offset
  obtain ⟨y,k,t,w⟩ := jayExit s (u.shut.after s x) (by rw [stayO s (by omega)]; have := u.o; omega)
  refine .inr ⟨y,t,.inr (u.toFrame.returnB s l r p k t ?_)⟩
  intro z b
  rcases u.zone z b.1.1 with d|⟨i,j⟩|⟨i,j⟩
  · exact d
  · exact False.elim (popVoid w i j b)
  exact False.elim (popVoid g i j b.1)

theorem Layer.answerO {I : Mark} (s : Size a c) (u : Layer a c P) (k : low a c x) (p : P x)
    (e : jCount a c (cut a c P x)%2=0) : Return a c I (cut a c P x) := by
  have := s.width; have := s.offset
  obtain ⟨l,r⟩ := k
  have b := u.toFloor.after s (x:=x) (lowerFlag s (by omega) (by omega))
  have q := survives (a:=a) (c:=c) (x:=x) u.toFrame.pair.1 (by omega) (by omega)
  have g := lessEdge s ⟨Nat.le_refl _,by omega⟩ q
  rw [sameEdge (x:=x) s (by omega) (by unfold rim; omega),u.h] at g
  have o := dPop (a:=a) (c:=c) (by omega) l r p
  have v := u.o; unfold O at v
  refine .inr ⟨_,q,.inr (common s ⟨b.after s (lowerFlag s (by omega) (by omega)),(u.shut.after s x).after s a,
    ?_,?_,?_,?_,by omega,?_⟩)⟩
  · intro z t; rcases u.zone z t.1.1 with h|h|h
    · exact .inl h
    · exact .inr h
    unfold High at h; exact False.elim (t.2 (by unfold D; omega))
  · unfold N; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact u.n
  · rw [stayO s (by omega)]; unfold O; omega
  · rw [jayStay s (by omega) (by unfold Jay; omega)]; exact e
  unfold Z; rw [cPop (by omega) (by omega),cPop (by omega) (by omega),show edge a (cut a c (cut a c P x) a)=1 by omega]
  exact u.z

theorem Layer.useAp {I : Mark} (s : Size a c) (u : Layer a c P) (k : low a c x) (p : P x)
    (t : cut a c P x (c+1)) (e : hCount a c (cut a c P x)%2=0)
    (v : ∀ Q, Six a c Q → I Q) : Return a c I (cut a c P x) := by
  have := s.width; have := s.offset
  refine .inr ⟨_,t,.inl (v _ ⟨u.after (u.toFrame.two s (.inl ⟨k,⟨by omega,by omega⟩⟩) p t),?_,?_⟩)⟩
  · rw [jayClear s (by omega)]
  have w : hCount a c (duo a c P x (c+1)) = hCount a c (cut a c P x) := by
    apply popEq
    intro y i j
    exact ⟨fun b => b.1,fun b => ⟨b,by unfold D; omega⟩⟩
  unfold duo at w; rw [w]; exact e

theorem sixO (s : Size a c) (u : Six a c P) (k : low a c x) (p : P x) :
    Return a c (Six a c) (cut a c P x) := by
  have := s.width; have := s.offset
  by_cases b : jCount a c (cut a c P x)%2=0
  · exact u.toLayer.answerO s k p b
  have lost : ∃ z, Jay a c z ∧ P z ∧ D a c x z := by
    apply Classical.byContradiction
    intro no
    have w : jCount a c (cut a c P x)=jCount a c P := by
      apply popEq; intro z i j
      exact ⟨fun d => d.1, fun d => ⟨d,fun g => no ⟨_,⟨i,j⟩,d,g⟩⟩⟩
    exact b (by rw [w]; exact u.j)
  obtain ⟨z,⟨i,j⟩,t,g⟩ := lost
  apply u.toLayer.useAp s k p (jayO s (u.shut.after s x) (by omega)).1 _ (fun _ d => d)
  have w : hCount a c (cut a c P x)=hCount a c P := by
    apply popEq
    intro y l r
    refine ⟨fun b => b.1,fun v => ⟨v,?_⟩⟩
    have m := u.sep z y ⟨i,j⟩ t ⟨l,r⟩ v
    unfold D at g; unfold low at k
    unfold D; omega
  rw [w]; exact u.e

theorem sixB (s : Size a c) (u : Six a c P) (l : a≤x) (r : x<a+c+1) (p : P x) :
    Return a c (Six a c) (cut a c P x) := by
  have := s.width; have := s.offset
  by_cases k : hCount a c (cut a c P x)=0
  · exact u.toLayer.answerB s l r p k
  obtain ⟨y,i,j,b⟩ := popPoint k
  have q := b.2; unfold D at q
  have t := (u.shut.after s x) (a+3) y (.inr (by omega)) b (by unfold D; omega)
  refine .inr ⟨_,t,.inl ⟨u.toLayer.after (u.toFrame.two s (.inr ⟨⟨by omega,r⟩,⟨by omega,by omega⟩⟩) p t),?_,?_⟩⟩
  · rw [jayStay s (by omega) (by unfold Jay; omega),jayStay s (by omega) (by unfold Jay; omega)]; exact u.j
  have w : hCount a c (duo a c P x (a+3))=0 := by
    apply pop0; intro z l' r' d; exact d.2 (by unfold D; omega)
  unfold duo at w; rw [w]
end
end EdgePass
