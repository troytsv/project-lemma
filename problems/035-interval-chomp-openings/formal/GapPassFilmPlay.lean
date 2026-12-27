import GapPassFilmCentral
import ZeroPassMatched
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable (s:Bounds a c k n) (p:Deck a c k n j P) (jl:4≤j) (q:∀ z,z≤a → (P (3*a+z) ↔ z≠j))
include s p jl q

theorem Deck.takeTop (l:4*a+k<x) (u:x≤5*a) (g:P x) (v:P (5*a) → x=5*a):
    Answer a c P (3*a+1) x:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have :=p.cap _ g
  refine ⟨p.q1,⟨g,by unfold D;omega⟩,matchedTip s (kept s.toSize p.f (by omega) (by omega))
    (by omega:3≤j) (by omega) ?_ ?_
    ((p.unseat s l u g).resolve_right (fun t=>by have :=v t.2;omega))⟩
  · intro z h;unfold duo cut D;rw [q _ h];omega
  intro z h r
  have :z≠5*a:=by intro b;subst z;exact h.2 (.inl (v h.1.1))
  have :=p.cap _ h.1.1;unfold duo cut D at h;omega

theorem Deck.play (e:pop P (5*a+2) (5*a+n)%2=0) : Loss a c off P:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction w:count P (5*a+n) using Nat.strongRecOn generalizing P with
  | ind t ih =>
    have :=p.idx
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,h,d⟩
    have :=p.cap _ h
    have step (y) (py:P y) (b:y≠x) (l:4*a+k<x) (r:4*a+k<y)
        (both:x≤5*a ∧ y≤5*a ∨ 5*a<x ∧ 5*a<y):False:=by
      have :=p.cap _ py
      have dec:=size_down (Q:=duo a c P x y) (fun _ t=>t.1.1) h
        (fun t=>t.1.2 (.inl rfl)) (5*a+n) (by omega)
      refine (Interval.recursion.mp d).2 ⟨y,⟨py,by unfold D;omega⟩,
        ih _ (w ▸ dec) (P:=duo a c P x y) (p.remove s h py b l r both)
          (fun z u=>(pairLow s l r (by omega)).trans (q z u)) ?_ rfl⟩
      rcases both with both|both
      · rw [popEq (Q:=P) (by intro z l r;unfold duo cut;rw [and_iff_left (by unfold D;omega),
          and_iff_left (by unfold D;omega)])]
        exact e
      have :=pairCount (b:=5*a+2) (t:=5*a+n) s (by omega) (by omega) h py b
        (by omega) (by omega) (by omega) (by omega)
      omega
    by_cases pos:5*a<x
    · obtain ⟨y,l,r,g,b⟩:=popOther (by omega) (by omega) h e
      exact step y g b (by omega) (by omega) (.inr (by omega))
    by_cases y:4*a+k<x
    · by_cases tip:x<5*a ∧ P (5*a)
      · obtain ⟨z,l,r,g,b⟩:=popOther (by omega) (by omega) h (p.tip s tip.2)
        exact step z g b y (by omega) (.inl (by omega))
      exact ((p.takeTop s jl q y (by omega) h (fun g=>by
        by_cases eq:x=5*a
        · exact eq
        exact (tip ⟨by omega,g⟩).elim)).flip (by unfold D;omega)).reject ⟨h,d⟩
    by_cases low:x≤3*a ∨ 3*a+n<x
    · exact p.stop s (fun _=>q) h (by omega) ⟨h,d⟩
    by_cases one:x=3*a+1
    · subst x
      by_cases tip:P (5*a)
      · exact (p.takeTop s jl q (by omega) (by omega) tip (fun _=>rfl)).reject ⟨h,d⟩
      have :=p.yp
      obtain ⟨z,l,r,g⟩:=popPoint (show pop P (4*a+k+1) (5*a+1)≠0 by omega)
      exact (p.takeTop s jl q (by omega) (by omega) g (fun v=>(tip v).elim)).reject ⟨h,d⟩
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤x by omega)
    by_cases even:pop (cut a c P (3*a+i)) (4*a+k+1) (5*a+1)%2=0
    · exact (p.northEven s (by omega) (by omega) h even).reject ⟨h,d⟩
    exact p.northOdd s jl q (by omega) (by omega) h (by omega) ⟨h,d⟩

#print axioms Deck.play
end
end Screen.DuoPass.Film
