import LastCutSpec
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t b r l u v w p x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

namespace LastCut

structure Frame (a c m : Nat) (P : Board) : Prop where
  cur : Current a c (2*m) m P
  fill : ∀ z,z<5*m-1 → coast a (2*m) m z → P z


def safe (a m : Nat) (P : Board) : Prop :=
  ∀ r,r<4 → pop P a (6*m-2+r)%2=1 → pop P (9*m-2+r) (10*m-2+r)%2=1

namespace Frame

theorem low (h : Frame a c m P) : ∀ z,z<m-2 → P z :=
  fun z u => h.fill z (by omega) (.inl u)

theorem reef (h : Frame a c m P) (e : Edge a c m) : ∀ z,2*m-2≤z → z<2*m+2 → P z :=
  fun z l u => h.fill z (by have := e.small; omega) (.inr ⟨l,.inr (.inl u)⟩)

theorem belt (h : Frame a c m P) (e : Edge a c m) (l : a-1≤x) (u : x<5*m-1) : P x := by
  have := e.eq; have := e.small
  exact h.fill x u (.inr ⟨by omega,.inr (.inr l)⟩)

theorem pin (h : Frame a c m P) (e : Edge a c m) : P (a-1) :=
  h.belt e (Nat.le_refl _) (by have := e.eq; have := e.small; omega)


theorem window (h : Frame a c m P) (e : Edge a c m) (test : PTest a c m)
    (u : i<m-2) :
    goodAt a c (wake a (2*m) m) P i ↔ i%2=1 ∧ pop P (7*m+i) (8*m+i)%2=0 := by
  have := e.eq; have := e.small; have := e.odd
  rw [test h.cur h.low (h.pin e) u,show 2*a-m+i=7*m+i by omega,show 2*a+i=8*m+i by omega]
  have r:=popfull (h.reef e)
  have w : Wn a P 0 i=i := by
    unfold Wn
    rw [popfull (fun z l v=>h.belt e (by omega) (by omega))]
    omega
  rw [w]
  constructor
  · exact fun g=>⟨g.1,g.2.1⟩
  · rintro ⟨o,d⟩
    exact ⟨o,d,0,by omega,h.belt e (by omega) (by omega),by intros;omega,by rw [ite_eq_left (rfl : (0:Nat)=0)];omega⟩


theorem hit (h : Frame a c m P) (e : Edge a c m) (test : PTest a c m)
    (strip : ∀ z,7*m+1≤z → z<9*m-4 → P z)
    (l : 7*m+1≤x) (u : x<9*m-4) :
    ∃ i, goodAt a c (wake a (2*m) m) (cut a c P x) i := by
  have := e.eq; have := e.small; have := e.odd
  have F : Frame a c m (cut a c P x) :=
    ⟨h.cur.cutAt (Nat.zero_le x),fun z v p=>⟨h.fill z v p,by unfold D; omega⟩⟩
  obtain ⟨i,t,o,lo,hi⟩ : ∃ i,i<m-2 ∧ i%2=1 ∧ 7*m+i≤x ∧ x<8*m+i := by
    by_cases b : x<8*m+1
    · exact ⟨1,by omega,by omega,by omega,b⟩
    · exact ⟨m-4,by omega,by omega,by omega,by omega⟩
  have d:=popDrop (Q:=cut a c P x) lo hi (strip x l u)
    (fun z k v => and_congr_right fun _ => by unfold D; omega)
  have r:=popfull (P:=P) (l:=7*m+i) (r:=8*m+i) (fun z k v=>strip z (by omega) (by omega))
  exact ⟨i,(F.window e test t).mpr ⟨o,by omega⟩⟩

theorem early (h : Frame a c m P) (e : Edge a c m) (pt : PTest a c m) (rt : RLaw a c m)
    (strip : ∀ z,7*m+1≤z → z<9*m-4 → P z) (s : safe a m P)
    (u : x<a) : ¬goodAt a c (wake a (2*m) m) P x := by
  have := e.eq; have := e.small; have := e.odd
  intro w
  have q:=h.cur.1 _ w.1
  unfold coast at q
  by_cases b : x<m-2
  · obtain ⟨o,d⟩ := (h.window e pt b).mp w
    have r:=popfull (P:=P) (l:=7*m+x) (r:=8*m+x) (fun z k v=>strip z (by omega) (by omega))
    omega
  by_cases j : x=a-1
  · subst x
    have g:=(takeJ e h.low).mp (recursion.mp w.2).1
    exact g.2 1 (by omega) (by omega) (h.belt e (by omega) (by omega))
  obtain ⟨r,hr,rfl⟩ : ∃ r,r<4 ∧ x=2*m-2+r := ⟨x-(2*m-2),by omega,by omega⟩
  obtain ⟨d,v⟩:=(rt r hr h.cur h.low (h.reef e) (h.pin e)
    (.inl (h.belt e (by omega) (by omega)))).mp w
  have := s r hr d
  omega

theorem enable (h : Frame a c m P) (e : Edge a c m) (rt : RLaw a c m)
    (l : a≤x) (u : r<4) (d : pop (cut a c P x) a (6*m-2+r)%2=1)
    (t : pop (cut a c P x) (9*m-2+r) (10*m-2+r)%2=0) :
    ∃ i, goodAt a c (wake a (2*m) m) (cut a c P x) i := by
  have := e.eq; have := e.small
  have g : ∀ z,z<a → P z → cut a c P x z := fun z k p=>⟨p,by unfold D; omega⟩
  refine ⟨_,(rt r u (h.cur.cutAt (Nat.zero_le x)) (fun z k=>g _ (by omega) (h.low z k))
    (fun z k v=>g _ (by omega) (h.reef e z k v)) (g _ (by omega) (h.pin e)) ?_).mpr ⟨d,t⟩⟩
  by_cases b : x=a
  · exact .inr ⟨h.belt e (by omega) (by omega),by unfold D; omega⟩
  · exact .inl ⟨h.belt e (by omega) (by omega),by unfold D; omega⟩

end Frame

end LastCut
end
end EvenG.LastFront
