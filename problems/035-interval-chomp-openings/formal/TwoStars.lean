import Canopy
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
structure Fork (a c r m : Nat) (P : Board) : Prop extends Roof a c r m P where
  firstB : T a P 0
  lowEnd : ∀ i, i<r → T a P i → i<m
  lastB : T a P (a-1)
  highEnd : ∀ i, r≤i → i<a → T a P i → i=a-1

structure Star (a c r m : Nat) (P : Board) : Prop extends Fork a c r m P where
  na : bot a P%2=0
  nb : low a r P%2=1
  C0 : top a P 0
  nc : num a P%2=1

theorem Fork.sub (f : Fork a c r m P) (b : Roof a c r m Q)
    (g : ∀ i, T a Q i → T a P i) (l : T a Q 0) (h : T a Q (a-1)) :
    Fork a c r m Q :=
  ⟨b,l,fun i t w => f.lowEnd i t (g _ w),h,fun i d e w => f.highEnd i d e (g _ w)⟩

theorem Fork.clear (f : Fork a c r m P) {Q : Board}
    (h : ∀ i, T a Q i → T a P i) : clear a r Q := by
  intro i d w j k u v
  have := f.lowEnd i d (h _ w)
  have := f.highEnd j k u (h _ v)
  have := f.length
  omega

theorem Fork.lower (f : Fork a c r m P) : P 0 ∧ ∀ x, m≤x → x<a → P x := by
  have := f.eq
  have := f.rd
  have := f.length
  have := f.pos
  exact ⟨f.closed (a+0) f.firstB _ (by unfold D; omega),
    fun x l u => f.closed (a+(a-1)) f.lastB _ (by unfold D; omega)⟩

theorem Fork.extra (f : Fork a c r m P) (e : bot a P%2=0) :
    ∃ x, 0<x ∧ x<m ∧ P x := by
  have := f.length
  have := f.size
  have := f.even
  have h := f.lower
  unfold bot at e
  rw [Gap.add _ (j:=1) (by omega) (by omega),Gap.add _ (l:=1) (j:=m) (by omega) (by omega),
      popSingle (x:=0) (by omega) (by omega) h.1 (by intro i g k _; omega),
      popfull (fun _ l u => h.2 _ l u)] at e
  exact popPoint (P:=P) (l:=1) (r:=m) (by omega)

theorem Fork.starBottom (f : Fork a c r m P) (n : endRow a P)
    (e : bot a P%2=1) (l : low a r P=1) : Loss a c off P := by
  have := f.rd
  have := f.pos
  have := f.even
  have b : high a r P=1 := popSingle (by omega) (by omega) f.lastB f.highEnd
  exact (loss (a:=a) (r:=r) ⟨f.field n,f.clear (fun _ d => d)⟩).mpr
    (.inr ⟨by omega,by omega,0,⟨by omega,f.firstB,by intro i g; omega⟩,by omega⟩)

theorem removeInner (s : Roof a c r m P)
    (q : T a P 0) (i : 0<x) (h : x<m)
    (p : x=1 ∨ ¬P 1) :
    low a r (cut a c P x)=1 ∧ ∀ j, top a (cut a c P x) j → j=0 := by
  have := s.rd
  have := s.pos
  have := s.away
  have := s.eq
  constructor
  · refine popSingle (by omega) (by omega) ((hitLow s.toRange (by omega) (by omega)).mpr ⟨q,i⟩) ?_
    intro j _ l k
    have u := (hitLow s.toRange (by omega) l).mp k
    by_cases e : j=0
    · exact e
    have v := s.closed (a+j) u.1 1 (by unfold D; omega)
    rcases p with p|p
    · omega
    exact False.elim (p v)
  · intro j u
    by_cases e : j=0
    · exact e
    have v := (cDown s.toCeiling u.1 (x:=1) (by omega)).2
    have := cutFloor s.toCeiling (by omega) u
    rcases p with p|p
    · omega
    exact False.elim (p v)

theorem Fork.inner (s : Fork a c r m P) (i : 0<x) (h : x<m) :
    Fork a c r m (cut a c P x) := by
  have := s.length
  have := s.pos
  have := s.eq
  have := s.size
  refine s.sub (s.stay _) (fun _ v => v.1) ⟨s.firstB,?_⟩ ⟨s.lastB,?_⟩ <;>
    unfold D <;> omega

theorem Fork.zeroReply (s : Fork a c r m P) (e : bot a P%2=0) (p : P x)
    (i : 0<x) (h : x<m) (k : x=1 ∨ ¬P 1) :
    Loss a c off (duo a c P x (2*a+0)) := by
  have := s.length
  have := s.pos
  have := s.size
  obtain ⟨l,r0⟩ := removeInner s.toRoof s.firstB i h k
  have u := s.inner i h
  obtain ⟨d,t⟩ := keepAB a c 0 (cut a c P x)
  have f := u.sub (u.stay (2*a+0)) (fun _ v => v.1)
    ((t _ (by omega)).mpr u.firstB) ((t _ (by omega)).mpr u.lastB)
  have dl : low a r (duo a c P x (2*a+0))=1 := by
    rw [← l]
    exact popEq (fun j _ i => t _ (by omega))
  refine f.starBottom ?_ (by rw [d]; have := bd (a:=a) (by omega) p c; omega) dl
  intro j v
  have := r0 j v.1
  exact v.2 (.inl (by omega))
end
end Layers
