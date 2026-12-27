import CrestPassWings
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
open Dawn
namespace Wing



def Live (a k m : Nat) (P : Board) :=
  P (3*a+3) ∧ P (3*a+(k+m)) ∧ ∀ x, P x → 4*a+k<x → 4*a+k+3<x ∧ x<4*a+k+m

theorem arch (s : Bounds a c k m) (h : Shelf a c k m P) (v : Live a k m P) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have first (Q) (h : Shelf a c k m Q) (r : Live a k m Q) : First a m 3 Q := by
    refine ⟨by omega,by omega,rfl,r.1,?_⟩
    intro j l u;rcases (by omega : j=1 ∨ j=2) with rfl|rfl
    · exact h.first
    exact h.second
  refine h.loss (I:=Live a k m) s v
    (fun _ _ d sub ke=>⟨ke _ (by omega) d.1,ke _ (by omega) d.2.1,fun x p=>d.2.2 _ (sub _ p)⟩)
    (fun _ r d=>stand s r (first _ r d)) (fun _ r d=>north s r (first _ r d)) ?_
  rintro Q r d x l u ⟨p,z⟩
  have q:=first _ r d
  by_cases f : x=3
  · subst x

    let R:=duo a c Q (3*a+3) (3*a+(k+m))
    have t : cut a c Q (3*a+3) (3*a+(k+m)):=⟨d.2.1,by unfold D;omega⟩
    refine (Interval.recursion.mp z).2 ⟨_,t,paired (P:=R) s (kept s.toSize r.f (by omega) (by omega))
      ⟨⟨r.zero,by unfold D;omega⟩,by unfold D;omega⟩ (fun p=>r.first p.1.1)
      (fun j l u=>⟨⟨r.mid _ l u,by unfold D;omega⟩,by unfold D;omega⟩)
      (fun x p b=>r.cap _ p.1.1 (by omega)) ?_ ?_ ?_ ?_⟩
    · change hs a R%2=0
      unfold R duo;rw [dual s t (by omega) (by omega),dual s p (by omega) (by omega)]
      have :=r.low;omega
    · rw [popEq (Q:=Q) (by intro y l u;unfold R;rw [duo_eq];apply and_iff_left_of_imp;intro p;have :=d.2.2 _ p (by omega);unfold Gone D;omega)]
      exact r.high
    · exact iff_of_false (by intro p;have :=r.cap _ p.1.1 (by omega);omega)
        (fun p=>p.2 (.inl rfl))
    intro p;have :=d.2.2 _ p.1.1 (by omega);omega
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

theorem oddReach (s : Bounds a c k m) (g : EvenY a c k m)
  (h : Odd a c k P) (z : Live a k m P) :
  Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w

  have pair (x) (p : P x) (l : 4*a+k<x) : Answer a c P (3*a+1) x := by
    have f:=h.toRail.after s h.parQ h.parY h.absent l p
    have u : x<5*a:=by have :=h.top _ p (by omega);omega
    have j : x≠4*a+k+1 := by
      intro e;subst x;exact h.absent (h.toRail.link s p (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega))
    exact ⟨h.q1,⟨p,by unfold D;omega⟩,arch s f
      ⟨⟨⟨z.1,by unfold D;omega⟩,by unfold D;omega⟩,
        ⟨⟨z.2.1,by unfold D;omega⟩,by unfold D;omega⟩,fun _ p=>z.2.2 _ p.1.1⟩⟩
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,d⟩
  by_cases l : x≤3*a
  · exact Narrow.allLow s h.f h.q0 h.q1 (h.toRail.mid s h.parY _ (by omega) (by omega))
      x l ⟨p,d⟩
  by_cases w : 4*a≤x
  · rcases h.top _ p w with rfl|⟨a',b⟩
    · exact h.tipExit s g ⟨p,d⟩
    exact ((pair _ p a').flip (by unfold D;omega)).reject ⟨p,d⟩
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  by_cases a' : i=1
  · subst i
    have e:=h.parY;unfold ys at e
    obtain ⟨y,l,u,q⟩:=popPoint (P:=P) (l:=4*a+k+1) (r:=5*a) (by omega)
    exact (pair _ q (by omega)).reject ⟨p,d⟩
  exact dive s g (closeBoth s).1 h.toRail h.parQ (h.toRail.mid s h.parY)
    h.absent (by omega) (by omega) ⟨p,d⟩

#print axioms oddReach
end Wing
end
end Screen.DuoPass.FifthHigh
