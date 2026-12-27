import GapPassBridgeQuiet
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 2700000
set_option maxRecDepth 5000

open CrestPass

namespace Bridge
open Pivot
variable {v b : Nat}

theorem Calm.loss (s:Bounds a c k n) (p:Calm a c k n P) : Loss a c off P:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction t:count P (5*a) using Nat.strongRecOn generalizing P with
  | ind r ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,l,d⟩
    by_cases h:x≤3*a
    · exact Narrow.allLow s p.f (p.first 0 (by omega)) (p.first 1 (by omega))
        (p.upper _ (by omega) (by omega)) _ h ⟨l,d⟩
    by_cases m:x≤3*a+2
    · by_cases e:x=3*a+1
      · subst x;exact (p.lower s).reject ⟨l,d⟩
      rw [show x=3*a+2 by omega] at l d
      exact ((p.lower s).flip (by unfold D;omega)).reject ⟨l,d⟩
    have h0:x≠4*a:=fun e=>p.cut (e ▸ l)
    by_cases w:3*a+n≤x ∧ x<4*a
    · exact p.outer s w.1 w.2 l d
    have cap:=p.top _ l
    apply (Interval.recursion.mp d).2
    by_cases u:x<4*a
    · obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤x by omega)
      obtain ⟨y,g,q⟩:=p.links.mate s (by omega) (by omega) (by omega) (by omega) l
      have h:=g
      unfold Link at h
      let T:=duo a c P (3*a+z) (3*a+y)
      have eq (j) (v:j<a) : T (3*a+j) ↔ P (3*a+j) ∧ j≠z ∧ j≠y:=by
        unfold T duo Interval.cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
      have high (j) (v:1≤j) (r:j≤n) : T (4*a+j) ↔ P (4*a+j) ∧ j<min z y:=by
        unfold T duo Interval.cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
      have dec:=size_down (Q:=T) (fun _ p=>p.1.1) l (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      refine ⟨_,⟨q,by unfold D;omega⟩,ih _ (t ▸ dec) (P:=T)
        ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),
        fun j v=>(eq _ (by omega)).mpr ⟨p.first _ v,by omega⟩,
        fun j v r=>(eq _ r).mpr ⟨p.upper _ v r,by omega⟩,
        fun h=>p.cut h.1.1,p.links.keep s g (fun j _ r=>eq j (by omega)) (by omega),
        fun j q=>p.top _ q.1.1,?_,Narrow.two (by omega) (by omega) (by omega) (by omega) l q (by omega) p.d c⟩ rfl⟩
      intro j v r e
      rw [high j v (by omega),high _ (by omega) (by omega),p.xp j v r e]
      exact and_congr_right fun _=>by omega
    obtain ⟨i,y,v,u',o,q,g⟩:=p.xp.mate s.e (by omega) (by omega) l
    let T:=duo a c P x y
    have dec:=size_down (Q:=T) (fun _ p=>p.1.1) l (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    have eq (j) (v:j≤4*a) : T j ↔ P j := by
      unfold T duo Interval.cut;rw [and_iff_left (by unfold D;omega),and_iff_left (by unfold D;omega)]
    have high (j) (v:1≤j) (r:j≤n) : T (4*a+j) ↔ P (4*a+j) ∧ j≠i ∧ j≠i+1:=by
      unfold T duo Interval.cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
    refine ⟨_,⟨q,by unfold D;omega⟩,ih _ (t ▸ dec) (P:=T)
      ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),
      fun j v=>(eq _ (by omega)).mpr (p.first _ v),
      fun j v r=>(eq _ (by omega)).mpr (p.upper _ v r),
      fun h=>p.cut h.1.1,⟨fun h=>p.links.gap h.1.1,?_,?_⟩,fun j q=>p.top _ q.1.1,?_,?_⟩ rfl⟩
    · rw [eq _ (by omega),eq _ (by omega)];exact p.links.last
    · intro j l r e;rw [eq _ (by omega),eq _ (by omega)];exact p.links.pairs _ l r e
    · intro j w r e
      rw [high _ w (by omega),high _ (by omega) (by omega),p.xp j w r e]
      exact and_congr_right fun _=>by omega
    rw [popEq (Q:=CrestPass.hole a P) (by intro j l r;exact not_congr (eq _ (by omega)))]
    exact p.d

#print axioms Calm.loss
end Bridge
end
end Screen.Coast.GapPass
