import CrestPassDawnJoin
import ZeroPassClose2
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
namespace Dawn


theorem bridgeLow (s : Bounds a c k m) (h : Shelf a c k m P)
    (v : First a m i P) (l : 4≤x) (v' : x≤m) (e : i=3) (u : x<a) (p : P (3*a+x)) :
    Answer a c P (3*a+x) (3*a+(m+1)) := by
  have :=s.w;have :=s.l;have :=s.sum;have :=s.offset
  let R:=duo a c P (3*a+x) (3*a+(m+1))
  have r : cut a c P (3*a+x) (3*a+(m+1)):=⟨h.mid _ (by omega) (by omega),by unfold D;omega⟩
  have f:=kept s.toSize h.f (x:=3*a+x) (y:=3*a+(m+1)) (by omega) (by omega)
  have q0 : R (3*a) := ⟨⟨h.zero,by unfold D;omega⟩,by unfold D;omega⟩
  have z : First a m i R := by
    obtain ⟨l',u',e',t,g⟩:=v
    exact ⟨l',u',e',⟨⟨t,by unfold D;omega⟩,by unfold D;omega⟩,fun j w y d=>g j w y d.1.1⟩
  have low : hs a R%2=0 := by
    unfold R duo;rw [dual s r (by omega) (by omega),dual s p (by omega) u];have :=h.low;omega
  have cap (t) (g : R t) : t<4*a := by
    apply Nat.lt_of_not_ge;intro b;have :=h.cap _ g.1.1 b;exact g.2 (by unfold D;omega)
  refine ⟨p,r,dawn s f q0 cap low ?_ z⟩
  rw [popSingle (x:=m+1) (by omega) (by omega) (fun p=>p.2 (.inl rfl)) (by
    intro j r u p;apply Classical.byContradiction;intro z
    exact p ⟨⟨h.mid j (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)]
  omega


def Reach (a k m : Nat) (P : Board) :=
  (∀ j, 3≤j → j≤m-2 → P (3*a+j)) ∧ P (3*a+(k+m))

theorem arch (s : Bounds a c k m) (h : Shelf a c k m P) (v : Reach a k m P) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have first (Q) (h : Shelf a c k m Q) (r : Reach a k m Q) : First a m 3 Q := by
    refine ⟨by omega,by omega,rfl,r.1 _ (by omega) (by omega),?_⟩
    intro j l u;rcases (by omega : j=1 ∨ j=2) with rfl|rfl
    · exact h.first
    exact h.second
  refine h.loss (I:=Reach a k m) s v
    (fun _ _ d _ ke=>⟨fun j l u=>ke _ (by omega) (d.1 _ l u),ke _ (by omega) d.2⟩)
    (fun _ r d=>stand s r (first _ r d)) (fun _ r d=>north s r (first _ r d)) ?_
  rintro Q r d x l u ⟨p,z⟩
  have q:=first _ r d
  by_cases f : x=3
  · subst x
    have kept : Room a c (3*a) (cut a c Q (3*a+3)):=⟨r.f.toReady.keep s.toSize (by omega),
      fun y l u=>⟨r.f.haveAt _ l u,by unfold D;omega⟩⟩
    exact (Interval.recursion.mp z).2 ⟨_,down s kept ⟨r.zero,by unfold D;omega⟩
      (fun p=>r.first p.1) (iff_of_false (fun p=>r.second p.1) (fun p=>p.2 (.inl rfl)))
      (fun j l u=>⟨d.1 _ (by omega) u,by unfold D;omega⟩) ⟨d.2,by unfold D;omega⟩
      (by intro x p l;exact (r.cap _ p.1 l).1)⟩
  by_cases b : k<x
  · exact (bridge s r q b u p).reject ⟨p,z⟩
  by_cases y : x≤m
  · exact (bridgeLow s r q (by omega) y rfl u p).reject ⟨p,z⟩
  have top : ¬∃ z, 4*a≤z ∧ cut a c Q (3*a+x) z := by
    rintro ⟨z,e,p⟩;have :=r.cap _ p.1 e;exact p.2 (by unfold D;omega)
  have eq : cut a c (flat a Q) (3*a+x) = cut a c Q (3*a+x) := by
    funext y;apply propext;constructor
    · exact fun t=>⟨t.1.1,t.2⟩
    exact fun t=>⟨⟨t.1,Nat.lt_of_not_ge (fun g=>top ⟨y,g,t⟩)⟩,t.2⟩
  have win:=stand s (r.flat s) (firstKeep s q (fun _ h=>h.1) (fun _ l h=>⟨h,l⟩))
    (fun _ h=>h.2)
  exact (Interval.recursion.mp win).2 ⟨_,⟨p,by omega⟩,by rwa [eq]⟩

#print axioms arch
end Dawn

end
end Screen.DuoPass.FifthHigh
