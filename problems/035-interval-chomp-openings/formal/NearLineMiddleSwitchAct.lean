import NearLineMiddleSwitchReplies
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine
open Fold

theorem splitReply (s : Size a c) (f : Burst a c t P) (g : Full a c P)
    (pos : 3≤h) (span : h+3≤t) (odd : h%2=1)
    (d : Trace P (3*a) (3*a+(h-2)) 1)
    (p : P (3*a+(h-2))) (q : ¬P (3*a+(h-1))) :
    Forms a c (duo a c P (a+t) (a+h)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.high;have := f.even
  have u:=splitPacket s f rfl pos span
  have n : ¬duo a c P (a+t) (a+h) (a+h):=fun p=>p.2 (.inl rfl)
  have j := d.odd (by omega)
  have keep : ∀ z,a≤z → z<a+(c-2) → z≠a+t → z≠a+h → duo a c P (a+t) (a+h) z :=
    fun z l r a b=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.row _ l r)
  refine .inr (.inr ⟨h,t,h,u,pos,odd,span,f.even,by omega,by omega,.inl rfl,odd,
    by intro z j w;omega,⟨u.prefixB _ (by omega),u.prefixB _ (by omega)⟩,n,n,?_,
    ⟨keep _ (by omega) (by omega) (by omega) (by omega),keep _ (by omega) (by omega) (by omega) (by omega)⟩,
    fun p=>p.1.2 (.inl rfl),?_,(g.keep s (fun _ _ _=>(duoSame (by omega) (by omega) (by omega) (by omega)))).either,fun p=>j.1 p.1.1,?_,fun _=>
      ⟨⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩,fun p=>q p.1.1⟩⟩)
  · intro z b v e
    exact iff_of_true (keep _ (by omega) (by omega) (by omega) (by omega))
      (keep _ (by omega) (by omega) (by omega) (by omega))
  · intro z b v e
    exact iff_of_true (keep _ (by omega) (by omega) (by omega) (by omega))
      (keep _ (by omega) (by omega) (by omega) (by omega))
  rw [show min h (h-2)=h-2 by omega]
  exact j.2.byEq (by omega) (by intro z b w;rw [duoEq];exact and_iff_left (by unfold D;omega))

theorem Returns.act (s : Size a c) (wl : WideLaw a c) (ox : OddExit a c)
    (f : Burst a c t P) (g : Full a c P) (d : Returns a t P) :
    ¬goodAt a c off P (a+t) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.high;have := f.even
  rcases d with d|@⟨u,pos,d,p,q,e⟩|@⟨h,pos,w,o,d,p,q⟩
  · exact refute (y:=a+(t-1)) ⟨survives (f.row _ (by omega) (by omega)) (by omega) (by omega),
      solved s wl ox (leftReply s f g d)⟩
  · exact refute (y:=3*a+(t-1)) ⟨⟨q,by unfold D;omega⟩,solved s wl ox (rightReply s f g pos d p e)⟩
  exact refute (y:=a+h) ⟨survives (f.row _ (by omega) (by omega)) (by omega) (by omega),
    solved s wl ox (splitReply s f g pos w o d p q)⟩

#print axioms Returns.act
end
end NearPass.Switch
