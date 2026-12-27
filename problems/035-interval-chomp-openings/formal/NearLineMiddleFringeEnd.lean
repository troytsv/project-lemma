import NearLineMiddleFringeLedge
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


open Hinge

theorem Shelf.loss (s : Size a c) (sw : GuardedLaw a c) (u : Shelf a c l P)
    (e : pairs P (2*a+k a c+1) (3*a-4)) : Loss a c off P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have center : pairs P (a+(c-2)) (a+2*(c-1)) :=
    fun _ _ _ _=>iff_of_true (u.row _ (by omega) (by omega)) (u.row _ (by omega) (by omega))
  have sh : Shifted a c P := ⟨u.zero,e,u.gap _ (by omega) (by omega),u.gap _ (by omega) (by omega),
    iff_of_false (u.gap _ (by omega) (by omega)) u.no,center,
    fun _ _ _=>u.row _ (by omega) (by omega)⟩
  refine sw (r:=l) ⟨u.toFrame,by omega,u.odd,by omega,
    fun _ _=>u.row _ (by omega) (by omega),?_,fun _ _ _=>u.row _ (by omega) (by omega),
    center.even (by omega),fun _ _=>(u.left _ (by omega) (by omega)).mpr (by omega),
    ?_,?_,?_,u.limit,.inr (.inl sh)⟩ (Neutral.paired s center)
  · exact fun _ _ _ _=>iff_of_true (u.row _ (by omega) (by omega)) (u.row _ (by omega) (by omega))
  · rw [u.left _ (by omega) (by omega)];omega
  · intro z b d h;rw [u.left _ (by omega) (by omega),u.left _ (by omega) (by omega)];omega
  intro z b d h
  by_cases t:z=3*a
  · subst z;exact iff_of_false u.empty u.first
  exact u.strip _ (by omega) d (by omega)

theorem Fringe.link (s : Size a c) (sw : GuardedLaw a c) (u : Fringe a c l P) :
    pair a c P (3*a-1) (3*a+1) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  let Q:=duo a c P (3*a-1) (3*a+1)
  have f:=u.ledge s
  have eq (z) (v : z<3*a-1) : Q z ↔ P z:=duoSame (by omega) (by omega) (by omega) (by omega)
  have p:=(u.left (3*a-1) (by omega) (by omega)).mpr (by omega)
  have q:=(u.high (3*a+1) (by omega)).mpr (by omega)
  apply both p q (by omega) (by omega) (by omega)
  apply Shelf.loss s sw (P:=Q) (l:=l)
  · refine ⟨⟨duoFrame u.toFrame (by omega) (by omega),u.lo,u.odd,u.hi,
      fun _ b d=>(eq _ (by omega)).mpr (u.row _ b d),
      fun _ b d=>(eq _ (by omega)).trans (f.left _ b d),
      fun h=>f.zero h.1.1,fun _ b d h=>f.gap _ b d h.1.1,?_,
      fun h=>f.empty h.1.1,?_,fun _ h=>f.limit _ h.1.1⟩,
      fun h=>h.1.2 (.inl rfl),fun h=>h.2 (.inl rfl)⟩
    · rw [popEq (Q:=P) (fun _ _ v=>eq _ v)];exact f.tail
    intro z b d h;unfold Q;rw [duoSame (by omega) (by omega) (by omega) (by omega),
      duoSame (by omega) (by omega) (by omega) (by omega),u.high _ (by omega),u.high _ (by omega)]
    omega
  intro z b d h;rw [eq _ (by omega),eq _ (by omega),u.left _ (by omega) (by omega),
    u.left _ (by omega) (by omega)];omega

#print axioms Fringe.link

end
end NearPass.Index
