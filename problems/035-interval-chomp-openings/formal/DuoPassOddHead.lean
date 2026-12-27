import DuoPassOddTop
import ZeroPassBend
import ZeroPassPaired
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Tides
open Islands Screen.DuoPass.FifthHigh
variable {l u r' : Nat}


theorem Rough.first (s : Bounds a c k n) (h : Rough a c k n P)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=1)
    (m : Islands.matched a k n P) : ¬goodAt a c off P (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  intro ⟨p,r⟩
  let W:=cut a c P (3*a+1)
  have f : Room a c (3*a) W := ⟨h.f.toReady.keep s.toSize (by omega),
     fun _ l u=>⟨h.f.haveAt _ l u,by unfold D;omega⟩⟩
  have q : W (3*a) := ⟨h.q0,by unfold D;omega⟩
  have g : ¬W (3*a+1) :=fun t=>t.2 (.inl rfl)
  have mid (t) (l : n<t) (u : t≤k) : W (3*a+t):=⟨h.mid s _ l u,by unfold D;omega⟩
  have eq:=toggle (a:=a) (by omega) (by omega) p c
  have cap (z) (p : W z) (l : 4*a<z) : 4*a+k<z ∧ z<5*a := by
    have :=h.cap _ p.1;unfold segment at this;have :=p.2;unfold D at this;omega
  have o : ys a k W%2=1 := by
    unfold ys;rw [popEq (Q:=P)]
    · exact h.right
    intro z l u;apply and_iff_left_of_imp;intro t;have :=h.floorY s t l u;unfold D;omega
  by_cases w : P (4*a) ↔ P (3*a+k+n)
  · obtain ⟨y,b,t,v,next⟩:=greatest (show pop W (4*a+k+1) (5*a)≠0 by unfold ys at o;omega)
    apply (Interval.recursion.mp r).2
    refine ⟨y,v,paired s ⟨f.toReady.keep s.toSize (by omega),fun _ l u=>
      ⟨f.haveAt _ l u,by unfold D;omega⟩⟩ ⟨q,by unfold D;omega⟩ (fun z=>g z.1)
      (fun z l u=>⟨mid z l u,by unfold D;omega⟩) (fun _ p=>cap _ p.1) ?_ ?_ ?_ ?_⟩
    · rw [popEq (Q:=CrestPass.hole a W) (by
        intro z l u;unfold CrestPass.hole;exact not_congr (and_iff_left (by unfold D;omega)))]
      change _ = pop (CrestPass.hole a W) 1 (a+1) at eq
      omega
    · have b:=popDrop (Q:=cut a c W y) b t v
        (by intro z l u;apply and_congr_right;intro _;unfold D;omega)
      unfold ys at o;change pop (cut a c W y) _ _ %2=0;omega
    · rw [←Nat.add_assoc]
      have same (z) (l : 3*a+1<z) (u:z≤4*a) : cut a c W y z ↔ P z := by
        unfold W cut; simp only [and_iff_left (show ¬D a c y z by unfold D;omega),
          and_iff_left (show ¬D a c (3*a+1) z by unfold D;omega)]
      rw [same _ (by omega) (by omega),same _ (by omega) (by omega)];exact w
    intro z
    exact next _ (by have :=z.2;unfold D at this;omega) (by omega) z.1
  have last:=Or.resolve_left m w
  have low : P (3*a+3) := by
    obtain ⟨i,b,t,e,v,_⟩:=h.headX;exact down s h.f v (by omega) (by unfold D;omega)
  apply bend s f q g ⟨h.q2 s,by unfold D;omega⟩ ⟨low,by unfold D;omega⟩ mid
    (fun z=>w (iff_of_true z.1 (down s h.f last (by omega) (by unfold D;omega))))
    ⟨last,by unfold D;omega⟩ cap ?_ o ?_ r
  · unfold hs W;omega
  obtain ⟨i,b,t,v⟩:=h.gap3 s
  have : i≠3 :=fun e=>v (e ▸ low)
  exact ⟨i,by omega,t,fun p=>v p.1⟩

theorem Rough.loss (sz : Bounds a c k n) (h : Rough a c k n P)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=1)
    (m : Islands.matched a k n P) : Loss a c off P := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind b ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,g⟩
    by_cases l : x≤3*a
    · exact allLow sz h.f h.q0 h.q1 (h.mid sz _ (by omega) (by omega)) x l ⟨p,g⟩
    by_cases b : x=3*a+1
    · subst x;exact h.first sz d m ⟨p,g⟩
    rcases h.cap x p with u|u|u
    · by_cases e : pop (cut a c P x) (4*a+2) (4*a+n+1)%2=0 ∨ pop (cut a c P x) (4*a+k+1) (5*a)%2=0
      · exact h.different sz d (by omega) u e ⟨p,g⟩
      have w:=(h.after sz (by omega : 3*a+1<x) u (by omega) (by omega)).2
      have eq:=toggle (by omega) u p c
      obtain ⟨y,r,b,q,v,f⟩:=w.play sz (by omega)
      have eq':=toggle (by omega) b q c
      have dec := size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      exact (recursion.mp g).2 ⟨y,q,ih _ (t ▸ dec) v (by omega) f rfl⟩
    · exact h.fromX sz d p u.1 u.2 ⟨p,g⟩
    exact h.fromY sz d p u.1 u.2 ⟨p,g⟩
end Tides

theorem oddHead (s : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : P (3*a+1)) (cap : ∀ y, P y → segment a k n y)
    (gap : ∃ i, 2≤i ∧ i≤n ∧ ¬P (3*a+i))
    (headX : ∃ i, 2≤i ∧ i≤n ∧ i%2=1 ∧ P (4*a+i) ∧ ∀ r, 2≤r → r<i → ¬P (4*a+r))
    (left : pop P (4*a+2) (4*a+n+1)%2=1) (right : pop P (4*a+k+1) (5*a)%2=1)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=1)
    (endpoints : (P (4*a) ↔ P (3*a+k+n)) ∨ P (4*a+k+n)) :
    Loss a c off P :=
  Tides.Rough.loss s ⟨⟨f,q0,q1,cap,gap⟩,headX,left,right⟩ d endpoints
#print axioms oddHead
end
end Screen.Coast.Narrow


