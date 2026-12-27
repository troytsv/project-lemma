import LowerWall
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}

def totalB (a : Nat) (P : Board) := pop (T a P) 0 a
/-- Charge missing middle indices against a budget of m even at larger widths. -/
def centers (a m r : Nat) (P : Board) := pop (T a P) m r - (r-2*m)
def safe (a r : Nat) (P : Board) := ∀ x, x≤r → ¬pair a r P x

structure Base (a c r m : Nat) (P : Board) : Prop extends Ceiling a c r m P where
  floor : ∀ i, i<a → P i

structure Deck (a c r m : Nat) (P : Board) : Prop extends Base a c r m P where
  par : totalB a P%2=0

theorem Base.down (s : Base a c r m P) : bot a P=a := by
  rw [bot,popfull (fun i _ => s.floor i),Nat.sub_zero]
theorem Base.up (s : Base a c r m P) (l : a≤x) : Base a c r m (cut a c P x) :=
  ⟨s.stay _,fun i w => ⟨s.floor _ w,by unfold D; omega⟩⟩
theorem Base.flat (s : Base a c r m P) (n : endRow a P) : Full a c r P :=
  ⟨s.field n,s.even,s.rd,fun _ v => s.floor _ (by have := s.rd; omega),
    fun _ u _ _ v => s.floor _ (by omega)⟩

theorem splitB (s : Range a c r) (P : Board) :
    totalB a P=low a r P+high a r P := Gap.add _ (by omega) s.wide
theorem cutCount (x c : Nat) (u : x<a) (t : T a P x) :
    totalB a (cut a c P (a+x))+1=totalB a P :=
  popDrop (by omega) u t (fun _ _ k => topMove u k)
theorem Deck.top (s : Deck a c r m P) (j) : Deck a c r m (cut a c P (2*a+j)) := by
  have h : totalB a (cut a c P (2*a+j))=totalB a P := popEq (fun _ _ d => (keepAB a c j P).2 _ d)
  exact ⟨s.up (by omega),by rw [h,s.par]⟩

theorem Deck.pairB (s : Deck a c r m P) (i1 : i<a) (j1 : j<a)
    (p : T a P i) (q : T a P j) (d : i≠j) : Deck a c r m (duo a c P (a+i) (a+j)) := by
  have k := cutCount i c i1 p
  have e := cutCount j c j1 ((topMove (c:=c) i1 j1).mpr ⟨q,Ne.symm d⟩)
  have := s.par
  exact ⟨(s.up (by omega)).up (by omega),by unfold duo; omega⟩

theorem Deck.oddMin (s : Deck a c r m P) (n : endRow a P)
    (g : ∀ b, first a r P b → b%2=1) : Loss a c off P := by
  have := s.par
  have := splitB s.toRange P
  apply (full (s.flat n) (by rw [s.down,s.a0])).mpr
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨_,b,_,_,h,q⟩; have := g b h; omega
  · rintro ⟨_,_,b,h,q,_⟩; have := g b h; omega

theorem Deck.blunt (s : Deck a c r m P) (n : endRow a P)
    (g : safe a r P) (ne : totalB a P≠2 ∨ ¬except a r P) : Loss a c off P := by
  have := s.par
  have := splitB s.toRange P
  apply (full (s.flat n) (by rw [s.down,s.a0])).mpr
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨x,_,l,v,_⟩; exact g x l v
  · intro h; have d := h.1; have t := h.2.1
    exact (ne.resolve_left (by omega)) h

theorem Deck.narrow (s : Deck a c r m P) (n : endRow a P)
    (g : ∀ i, i<r → T a P i → ∀ j, r≤j → j<a → T a P j → j<i+r) :
    Loss a c off P := by
  apply s.blunt n _ (.inr ?_)
  · intro x u w
    obtain ⟨l,h⟩ := w
    obtain ⟨i,_,d,q⟩ := popPoint (show left a P x≠0 by omega)
    obtain ⟨j,b,e,t⟩ := popPoint (show right a r P x≠0 by omega)
    have := g i (by omega) q j (by omega) e t
    omega
  · rintro ⟨_,_,b,p,_,u,q⟩
    have := g b p.1 p.2.1 _ (by omega) u q; omega

theorem Base.full0 (s : Base a c r m P) (p : T a P x) (u : x<a)
    (n : endRow a (cut a c P (a+x))) (t : totalB a P%2=0) :
    losesAfter a c P (a+x) := by
  have b := s.up (x:=a+x) (by omega)
  have := splitB s.toRange (cut a c P (a+x))
  have := cutCount x c u p
  intro w
  have := ((full (b.flat n) (by rw [b.down,s.a0])).mp w).1
  omega
end
end Layers
