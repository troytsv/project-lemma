import NearLineMiddleSwitchForms
import NearLineMiddlePassBurst
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine
open Fold

inductive Returns (a t : Nat) (P : Board) : Prop
| left (d : Trace P (3*a) (3*a+(t-1)) 3)
| right {u : Nat} (pos : u=t-2 ∨ 3≤t ∧ u=t-3)
    (d : Trace P (3*a) (3*a+u) 2) (p : P (3*a+u)) (q : P (3*a+(t-1)))
    (blank : ∀ z,3*a+u<z → z<3*a+(t-1) → ¬P z)
| split {h : Nat} (pos : 3≤h) (span : h+3≤t) (odd : h%2=1)
    (d : Trace P (3*a) (3*a+(h-2)) 1)
    (p : P (3*a+(h-2))) (q : ¬P (3*a+(h-1)))

theorem leftReply (s : Size a c) (f : Burst a c t P) (g : Full a c P)
    (d : Trace P (3*a) (3*a+(t-1)) 3) :
    Forms a c (duo a c P (a+t) (a+(t-1))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.high;have := f.even
  have u := f.after (x:=a+(t-1)) (h:=t-1) s (.inl ⟨rfl,rfl⟩)
  refine .inl ⟨_,makeOne u (by omega) (by omega) (by omega) ?_ (d.byEq ?_) (g.keep s (fun _ _ _=>(duoSame (by omega) (by omega) (by omega) (by omega))))⟩
  · intro z j l q
    rw [duoBefore (by omega) (by omega),duoBefore (by omega) (by omega),
      and_iff_right (f.row _ (by omega) (by omega)),and_iff_right (f.row _ (by omega) (by omega))]
    omega
  intro z j l;rw [duoEq];exact and_iff_left (by unfold D;omega)

theorem rightReply (s : Size a c) (f : Burst a c t P) (g : Full a c P)
    {u : Nat} (pos : u=t-2 ∨ 3≤t ∧ u=t-3) (d : Trace P (3*a) (3*a+u) 2)
    (p : P (3*a+u)) (blank : ∀ z,3*a+u<z → z<3*a+(t-1) → ¬P z) :
    Forms a c (duo a c P (a+t) (3*a+(t-1))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.high;have := f.even
  have w := f.after (x:=3*a+(t-1)) (h:=t) s (.inr ⟨rfl,rfl⟩)
  have b : ¬duo a c P (a+t) (3*a+(t-1)) (a+t) := fun p=>p.1.2 (.inl rfl)
  refine .inr (.inl ⟨t,t,w.toFrame,f.low,by omega,f.high,f.even,f.even,w.high,w.prefixB,
    w.lowC,w.highC,w.evenC,w.roof,b,b,?_,⟨w.prefixB _ (by omega),w.prefixB _ (by omega)⟩,
    ?_,⟨u,.inr ⟨rfl,pos,⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩,?_,?_⟩,(g.keep s (fun _ _ _=>(duoSame (by omega) (by omega) (by omega) (by omega))))⟩)
  · intro z j l q
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤z by omega)
    rw [Nat.add_assoc];exact iff_of_true (w.prefixB _ (by omega)) (w.prefixB _ (by omega))
  · intro z j l q
    exact iff_of_true ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.row _ (by omega) (by omega)))
      ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.row _ (by omega) (by omega)))
  · apply d.byEq; intro z j l;rw [duoEq];exact and_iff_left (by unfold D;omega)
  intro z j l v
  exact blank _ j (by have :=v.2;unfold D at this;omega) v.1.1

theorem splitPacket (s : Size a c) (f : Burst a c t P)
    (w : x=a+h) (v : 3≤h) (u : h+3≤t) :
    Spine.Packet a c h (duo a c P (a+t) x) := by
  have := s.width;have := s.offset;have := s.even
  have := f.low;have := f.high;have := f.even
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (a+t) x
  have g : ∀ z, 2*a+k a c≤z → z<3*a → (Q z ↔ cut a c P (a+t) z) := by
    intro z j u
    exact ⟨And.left,fun y=>⟨y,by have := y.2;unfold D at *;omega⟩⟩
  refine ⟨duoFrame f.toFrame (by omega) (by omega), f.stock.same
    (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)),?_,?_,?_,?_,?_,?_⟩
  · exact fun _ _=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      (f.row _ (by omega) (by omega))
  · intro i b;rw [duoEq];unfold D
    exact ⟨by omega,fun h=>⟨f.near _ (by omega) (by omega),by omega⟩⟩
  · intro i b p j d u
    have := p.1.2;unfold D at this
    have : j=t ∨ a+j=x := by
      by_cases m : j=t ∨ a+j=x
      · exact m
      exact False.elim (u ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
        (f.row _ (by omega) (by omega))))
    omega
  · unfold Anchor.far;rw [popEq g];exact f.count
  · intro z p;have := p.1.2;have := p.2;unfold D at *;omega
  intro i b p;have := p.1.2;unfold D at this;omega


#print axioms splitPacket
end
end NearPass.Switch
