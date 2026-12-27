import CoastPassStrandPlay
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Strand
open Narrow

theorem twinned.mate (w : twinned n b P) (en:n%2=0) (l:b<x) (u:x≤b+n) (p:P x) :
    ∃ i y, 1≤i ∧ i<n ∧ i%2=1 ∧ P y ∧ (x=b+i ∧ y=b+(i+1) ∨ y=b+i ∧ x=b+(i+1)) := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega:b≤x)
  by_cases v:t%2=1
  · exact ⟨t,_,by omega,by omega,v,(w t (by omega) (by omega) v).mp p,.inl ⟨rfl,rfl⟩⟩
  exact ⟨t-1,_,by omega,by omega,by omega,(w (t-1) (by omega) (by omega) (by omega)).mpr
    (by rwa [show t-1+1=t by omega]),.inr ⟨rfl,by omega⟩⟩

theorem Rack.loss (s:Bounds a c k n) (h:Rack a c k n P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction t:count P (5*a) using Nat.strongRecOn generalizing P with
  | ind m ih =>
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,b⟩
    by_cases lo:x≤3*a
    · exact localLow s h.f h.q0 h.q
        ⟨n+2,by omega,by omega,(h.mid _ (by omega) (by omega)).mpr (by omega)⟩
        h.cap h.d x lo ⟨p,b⟩
    by_cases mi:3*a+n<x ∧ x≤4*a
    · exact h.place s x mi.1 mi.2 p b
    have :=h.cap _ p
    obtain ⟨z,i,y,u,l,g,o,q,r⟩ : ∃ z i y, (z=3*a ∨ z=4*a) ∧ 1≤i ∧ i<n ∧ i%2=1 ∧ P y ∧
        (x=z+i ∧ y=z+(i+1) ∨ y=z+i ∧ x=z+(i+1)) := by
      by_cases e:x≤4*a
      · obtain ⟨i,y,w⟩:=h.pair.mate s.e (by omega) (by omega) p
        exact ⟨_,i,y,.inl rfl,w⟩
      obtain ⟨i,y,w⟩:=h.xp.mate s.e (by omega) (by omega) p
      exact ⟨_,i,y,.inr rfl,w⟩
    let R:=duo a c P x y
    have keep (v) (m:v≤4*a) : R v ↔ P v ∧ v≠x ∧ v≠y := by
      simp only [R,duo,cut,D,and_assoc];exact and_congr_right fun _=>by omega
    have top (j) (l:1≤j) (u':j≤n) : R (4*a+j) ↔ P (4*a+j) ∧
        ((z=4*a ∧ j≠i ∧ j≠i+1) ∨ (z=3*a ∧ j<i)) := by
      simp only [R,duo,cut,D,and_assoc];exact and_congr_right fun _=>by omega
    have c₀ : Core a c k n R := by
      refine ⟨CrestPass.kept s.toSize h.f (by omega) (by omega),
        (keep _ (by omega)).mpr ⟨h.q0,by omega,by omega⟩,?_,?_,?_⟩
      · intro v l w;rw [keep _ (by omega),h.mid v l w];omega
      · rw [keep _ (by omega),keep _ (by omega),h.tip,and_iff_left (by omega),and_iff_left (by omega)]
      intro j l u' o'
      rw [keep _ (by omega),keep _ (by omega),h.pair _ l u' o']
      exact and_congr_right fun _=>by omega
    apply (recursion.mp b).2
    refine ⟨y,⟨q,by unfold D;omega⟩,?_⟩
    by_cases q1 : R (3*a+1)
    case neg =>
      rw [keep _ (by omega)] at q1
      have :=h.q
      have :z=3*a ∧ i=1 :=by
        by_cases e:z=3*a ∧ i=1
        · exact e
        exact False.elim (q1 ⟨h.q,by omega,by omega⟩)
      refine Core.stop (P:=R) s c₀ ?_ (by rw [keep _ (by omega)];exact q1)
      intro v w
      have :=h.cap _ w.1.1
      have :=w.1.2;have t:=w.2;unfold D at this t;omega
    have dec:=size_down (Q:=R) (fun _ p=>p.1.1) p (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    refine ih _ (t ▸ dec) (P:=R) ⟨c₀,q1,?_,fun v p=>h.cap _ p.1.1,?_⟩ rfl
    · rcases u with rfl|rfl
      · exact Narrow.two (by omega) (by omega) (by omega) (by omega) p q (by omega) h.d c
      unfold Narrow.even
      rw [popEq (Q:=CrestPass.hole a P)]
      · exact h.d
      intro v l u
      unfold CrestPass.hole;rw [keep _ (by omega),and_iff_left (by omega)]
    intro v l u' o'
    rw [top v l (by omega),top _ (by omega) (by omega),h.xp _ l u' o']
    exact and_congr_right fun _=>by omega

#print axioms Rack.loss
end Strand
end
end Screen.Coast
