import EvenRayMosaic
namespace Layers.Ray
open Interval
noncomputable section
variable {a c r m i j k x y z l h p q u v d t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

open Blocks

theorem windowSeg (s : Size a c r m) (d : Check m r x) :
    window a m x (seg (2*a+t))=min t x-(x-m) := by
  have := s.am; have := d.1
  unfold window
  rw [band (p:=2*a+x-m) (q:=min (2*a+t) (2*a+x)) (by omega) (by omega)
    (by intro z l u; unfold seg; omega)]
  omega

theorem rows (a t) : Floor a (seg (2*a+t)) :=
  fun _ h => by unfold seg; omega

theorem windowInitial (s : Size a c r m) (d : Check m r x) :
    window a m x (cut a c (seg (2*a+t)) (2*a))=min t x-(x-m) := by
  have := s.am; have := d.1; have := d.2.1
  rw [←windowSeg s d]
  exact popEq (fun _ _ _ => and_iff_left (by unfold D; omega))

theorem winTop (s : Size a c r m) (k : t<r) :
    parity a m r (cut a c (seg (2*a+t)) (2*a)) ↔ r-m<t ∧ t%2=0 := by
  have := s.rm; have := s.od; have := s.ev
  constructor
  · intro h
    have d : Check m r r:=⟨by omega,by omega,by omega⟩
    have e := h r d; rw [windowInitial s d] at e; omega
  intro p i d
  rw [windowInitial s d]; unfold Check at d; omega

def late (a r m t x : Nat) :=
  (Check m r x ∧ (t≤x-m ∨ (t%2=1 ∧ t<x))) ∨
  (x=2*a ∧ r-m<t ∧ t%2=0)

theorem lateLow (s : Size a c r m) (h : x<a) :
    goodAt a c off (seg (2*a+t)) x ↔ late a r m t x := by
  have := s.od
  constructor
  · intro w
    have d := (rows a t).spine s h w
    have v := (checkMove s (rows a t) d).mp w
    rw [windowSeg s d] at v
    refine .inl ⟨d,?_⟩
    unfold Check at d; omega
  rintro (⟨d,h⟩|q)
  · apply stackWin s (rows a t) d
    rw [windowSeg s d]; unfold Check at d; omega
  omega

theorem lateShort (s : Size a c r m) (k : t+1<r) :
    goodAt a c off (seg (2*a+t)) x ↔ late a r m t x := by
  have := s.am; have := s.m3; have := s.rm
  by_cases h : x<a
  · exact lateLow s h
  have g : Mosaic a r (seg (2*a+t)) := ⟨rows a t,fun z v => by unfold seg at v; omega,
    by unfold seg; omega⟩
  rw [g.moves s]
  constructor
  · rintro (⟨w,_⟩|⟨l,u,z,f⟩)
    · have := w.2.1; omega
    right
    have eq : x=2*a := by
      unfold seg at u; unfold cut seg D at z; omega
    subst x
    exact ⟨rfl,(winTop s (by omega)).mp f⟩
  rintro (⟨w,_⟩|⟨rfl,e,b⟩)
  · have := w.2.1; omega
  exact .inr ⟨by omega,by unfold seg; omega,fun e => e.2 (.inl rfl),(winTop s (by omega)).mpr ⟨e,b⟩⟩

end
end Layers.Ray
