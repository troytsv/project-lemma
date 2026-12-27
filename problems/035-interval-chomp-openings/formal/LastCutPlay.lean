import LastCutStep
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t b r l u v w p x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

namespace LastCut

theorem Pair.play (e : Edge a c m) (pt : PTest a c m) (rt : RLaw a c m) (h : Pair a c m r p P) :
    Loss a c (wake a (2*m) m) P := by
  have := e.eq; have := e.small
  induction w : count P (10*m) using Nat.strongRecOn generalizing P p with
  | ind n ih =>
    refine recursion.mpr ⟨full h.frame.low (h.frame.pin e),?_⟩
    rintro ⟨x,px,win⟩
    by_cases l : x<a
    · exact h.frame.early e pt rt h.strip (h.safeTest e) l ⟨px,win⟩
    suffices (∃ i, goodAt a c (wake a (2*m) m) (cut a c P x) i) ∨
        ∃ y t, cut a c P x y ∧ Pair a c m r t (duo a c P x y) by
      rcases this with u|⟨y,t,q,j⟩
      · exact (recursion.mp win).2 u
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) px
        (fun p=>p.1.2 (.inl rfl)) (10*m) (by have :=h.cap _ px;have :=h.gap;omega)
      exact (recursion.mp win).2 ⟨y,q,ih _ (w ▸ dec) j rfl⟩
    by_cases u : x≤6*m
    · rcases h.lower e rt (by omega) u px with g|⟨d,k,v,o⟩
      · exact .inl g
      exact .inr ⟨_,_,h.step e px d k v o⟩
    by_cases b : loose m r x
    · obtain ⟨y,q,j⟩:=h.exchange e px b
      exact .inr ⟨y,_,q,j⟩
    exact .inl (h.upper e pt rt (by omega) px b)

theorem poolCount (e : Edge a c m) (k : r≤2) (f : ∀ z, loose m r z → P z) :
    pop (pool m r P) 0 (10*m)%2=1 := by
  have :=e.small; have :=e.odd
  have g : ∀ z,pool m r P z ↔ loose m r z := fun z=>⟨fun p=>p.2,fun p=>⟨f z p,p⟩⟩
  have q : pop (pool m r P) (9*m-2+r) (10*m)=r%2 := by
    by_cases b : r=1
    · rw [popSingle (x:=10*m-1) (by omega) (by omega) ((g _).mpr (.inr (.inr ⟨b,rfl⟩)))]
      · omega
      intro z l u p
      have h:=(g z).mp p; unfold loose at h;omega
    · rw [pop0]
      · omega
      intro z l u p
      have h:=(g z).mp p; unfold loose at h;omega
  rw [Gap.add _ (j:=6*m+1) (by omega) (by omega),Gap.add _ (l:=6*m+1) (j:=7*m+1) (by omega) (by omega),
    Gap.add _ (l:=7*m+1) (j:=9*m-4) (by omega) (by omega),
    Gap.add _ (l:=9*m-4) (j:=9*m-2+r) (by omega) (by omega),q,
    pop0 (l:=0) (r:=6*m+1) (fun z _ h p=>by have t:=(g z).mp p; unfold loose at t;omega),
    popfull (l:=6*m+1) (r:=7*m+1) (fun z l u=>(g z).mpr (.inl ⟨l,u⟩)),
    pop0 (l:=7*m+1) (r:=9*m-4) (fun z l u p=>by have t:=(g z).mp p; unfold loose at t;omega),
    popfull (l:=9*m-4) (r:=9*m-2+r) (fun z l u=>(g z).mpr (.inr (.inl ⟨l,u⟩)))]
  omega

end LastCut
end
end EvenG.LastFront
