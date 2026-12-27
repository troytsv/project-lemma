import NearLineMiddleSwitchSetTwo
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine

theorem Third.full (f : Third a c h y r P) : Full a c P := by
  intro z l r p
  rcases f.stock with g|g
  · exact g
  have := popDrop (Q:=fun j=>P j ∧ j≠z) l r p (fun _ _ _=>Iff.rfl)
  unfold Anchor.far at g; omega

theorem Third.turn (s : Size a c) (f : Third a c h y r P) (b : r=h) :
    Dual a c y (h-1) (duo a c P (a+(h-1)) (3*a+(h-2))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.odd;have := f.span;have := f.even;have := f.top
  have := f.pos;have := f.before;have := f.parity
  have m : secondPoint a (h-1) (3*a+(h-2)) := .inr (by omega)
  have u := f.toPacket.drop s (by omega) (by omega) (by omega) m (by unfold secondPoint at m; omega)
  refine ⟨u.toFrame,by omega,by omega,by omega,f.even,by omega,u.high,u.prefixB,u.lowC,
    u.highC,u.evenC,u.roof,fun p=>f.second p.1.1,fun p=>p.1.2 (.inl rfl),?_,
    ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.1,
     (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.2⟩,
    f.endB.byEq (by omega) (fun z j w => duoSame (by omega) (by omega) (by omega) (by omega)),
    ⟨h-1,.inl ⟨by omega,rfl⟩,?_,by intro z j w;omega⟩,(f.full.keep s (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega)))⟩
  · intro z l v o
    by_cases d : z=a+(h-1)
    · subst z
      rw [show a+(h-1)+1=a+h by omega]
      exact iff_of_false (fun p=>p.1.2 (.inl rfl)) (fun p=>f.first p.1.1)
    by_cases t : z<a+(h-1)
    · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
      rw [Nat.add_assoc];exact iff_of_true (u.prefixB _ (by omega)) (u.prefixB _ (by omega))
    rw [duoSame (by omega) (by omega) (by omega) (by omega),
        duoSame (by omega) (by omega) (by omega) (by omega)]
    exact f.mid _ (by omega) v (by omega)
  have ll:= f.line
  rw [show min r (h-2)=h-2 by omega] at ll
  have tr:= shiftOnly (by omega) (by omega) f.d0 ll
  rw [show 3*a+(h-1)=3*a+(h-2)+1 by omega]
  exact .skip ((tr.weaken (by omega)).byEq (fun z j r =>
    (f.toPacket.afterD s (by omega) (by omega) (by omega) m j (by omega)).trans
      (and_iff_left (by omega)))) (fun p=>p.2 (.inl rfl))

theorem Third.special (s : Size a c) (f : Third a c h y r P)
    (d : r=h) (v : z=a+(h-1) ∨ z=3*a+(h-2)) :
    Hall.Answer a c (Forms a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.odd;have := f.span;have := f.even;have := f.top
  have := f.pos;have := f.before;have := f.parity
  rcases v with rfl|rfl
  · exact .inr ⟨_,⟨(f.tag d).1,by unfold D; omega⟩,.inr (.inl ⟨_,_,f.turn s d⟩)⟩
  refine .inr ⟨_,survives f.guardB.2 (by omega) (by omega),.inr (.inl ⟨y,h-1,?_⟩)⟩
  change Dual a c y (h-1) (duo a c P (3*a+(h-2)) (a+(h-1)))
  rw [swapped]; exact f.turn s d

#print axioms Third.special
end
end NearPass.Switch
