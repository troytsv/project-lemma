import CrestPassDark
import CrestPassDawnClear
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


theorem firstKeep {Q : Board} (s : Bounds a c k m) (v : First a m i P)
    (sub : ∀ x, Q x → P x) (ke : ∀ x, x<4*a → P x → Q x) : First a m i Q := by
  have :=s.offset;have :=s.sum
  obtain ⟨r,t,u,p,z⟩:=v
  exact ⟨r,t,u,ke _ (by omega) p,fun j a b y=>z j a b (sub _ y)⟩

theorem north (s : Bounds a c k m) (h : Shelf a c k m P)
    (v : First a m i P) : ¬goodAt a c off P (3*a-1) := by
  have :=s.w;have :=s.l
  obtain ⟨r,t,u,p,z⟩:=v
  exact AtEnd.low s h.f h.zero h.first (h.mid _ (by omega) (by omega)) ⟨by omega,u,p,z⟩ t

theorem dusk (s : Bounds a c k m) (h : Shelf a c k m P)
    (v : First a m i P) (g : Night a k m P) : Loss a c off P :=
  h.loss (I:=fun Q=>First a m i Q ∧ Night a k m Q) s ⟨v,g⟩
    (fun _ _ d sub ke=>⟨firstKeep s d.1 sub ke,fun t=>d.2 (sub _ t)⟩)
    (fun _ r d=>r.stop s d.2) (fun _ r d=>north s r d.1) (fun _ r d _=>r.qa s d.2)

theorem rise (s : Bounds a c k m) (h : Shelf a c k m P)
    (v : Clear a k m i P) : Loss a c off P := by
  have :=s.w;have :=s.l;have :=s.sum;have :=s.offset
  refine h.loss (I:=Clear a k m i) s v
    (fun _ _ d sub ke=>⟨firstKeep s d.1 sub ke,fun j l u=>ke _ (by omega) (d.2 _ l u)⟩)
    (fun _ r d=>stand s r d.1) (fun _ r d=>north s r d.1) ?_
  rintro Q r d x l u ⟨p,z⟩
  by_cases b : k<x
  · exact (bridge s r d.1 b u p).reject ⟨p,z⟩
  by_cases top : ∃ y, 4*a≤y ∧ cut a c Q (3*a+x) y
  · have g : x≤m := by
      obtain ⟨y,v,t⟩:=top
      have :=r.cap _ t.1 v;have :=t.2;unfold D at this;omega
    obtain ⟨_,ans⟩:=clearLow s r d l g p top
    exact ans.reject ⟨p,z⟩
  have eq : cut a c (flat a Q) (3*a+x) = cut a c Q (3*a+x) := by
    funext y;apply propext;constructor
    · exact fun t=>⟨t.1.1,t.2⟩
    exact fun t=>⟨⟨t.1,Nat.lt_of_not_ge (fun g=>top ⟨y,g,t⟩)⟩,t.2⟩
  have win:=stand s (r.flat s) (firstKeep s d.1 (fun _ h=>h.1) (fun _ l h=>⟨h,l⟩))
    (fun _ h=>h.2)
  exact (Interval.recursion.mp win).2 ⟨_,⟨p,by omega⟩,by rwa [eq]⟩

#print axioms dusk
#print axioms rise
end Dawn

end
end Screen.DuoPass.FifthHigh
