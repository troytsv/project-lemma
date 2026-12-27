import TerminalPlay
namespace Rim
open Interval
noncomputable section
variable {a c x : Nat} {P : Board}

def edge (a : Nat) (P : Board) := bit P a + bit P (a+1)
def toe (a : Nat) (P : Board) := bit P (a+2)
def pin (a x : Nat) := x≤2 ∨ (a-3≤x ∧ x<a)
def zed (a c x : Nat) := a+2≤x ∧ x<a+c+1
def rim (a x : Nat) := a≤x ∧ x<a+2

structure Floor (a c : Nat) (P : Board) : Prop where
  pinOK : ∀ x, pin a x → P x
  link : ∀ x, zed a c x → P x → ∀ y, 3≤y → a+y≤x → P y

structure Deck (a c : Nat) (P : Board) : Prop extends Floor a c P where
  rangeOK : ∀ x, P x → x<a+4-2*c ∨ a-3≤x ∧ x<a+c+1

inductive Line (n o h z t : Nat) : Prop where
  | one : n%2=0 → o%2=0 → h=0 → z%2=0 → t=0 → Line n o h z t
  | two : n%2=1 → o%2=0 → h=0 → z%2=1 → t=1 → Line n o h z t
  | three : n%2=0 → o%2=0 → h=1 → z%2=1 → t=1 → Line n o h z t
  | four : n%2=1 → o%2=1 → h=1 → z%2=1 → t=1 → Line n o h z t

def table (a c : Nat) (P : Board) := Line (N c P) (O a c P) (edge a P) (Z a c P) (toe a P)
structure Ground (a c : Nat) (P : Board) : Prop extends Deck a c P where
  line : table a c P

theorem Floor.three (d : Floor a c P) : P 0 ∧ P 1 ∧ P 2 :=
  ⟨d.pinOK _ (.inl (by decide)), d.pinOK _ (.inl (by decide)), d.pinOK _ (.inl (by decide))⟩

theorem Floor.edge3 (s : Size a c) (d : Floor a c P) : P (a-3) ∧ P (a-2) ∧ P (a-1) := by
  have := s.width; have := s.offset
  exact ⟨d.pinOK _ (.inr ⟨by omega,by omega⟩),d.pinOK _ (.inr ⟨by omega,by omega⟩),
    d.pinOK _ (.inr ⟨by omega,by omega⟩)⟩

theorem Floor.sum (d : Floor a c P) : bit P 0 + bit P 1 + bit P 2 = 3 := by
  rw [bit1 d.three.1,bit1 d.three.2.1,bit1 d.three.2.2]

theorem Floor.after (s : Size a c) (d : Floor a c P) (no : ¬pin a x) :
    Floor a c (cut a c P x) := by
  have := s.width; have := s.offset
  constructor
  · intro y e
    have ne : y≠x := by intro eq; exact no (eq ▸ e)
    unfold pin at e
    exact survives (d.pinOK y e) ne (by omega)
  · intro z h p y l r
    have b := d.link _ h p.1 y l r
    have m := p.2
    unfold zed at h; unfold D at m
    exact survives b (by omega) (by omega)

theorem Deck.after (s : Size a c) (d : Deck a c P) (no : ¬pin a x) :
    Deck a c (cut a c P x) := ⟨d.toFloor.after s no,fun y p => d.rangeOK y p.1⟩

theorem Deck.sz (s : Size a c) (d : Deck a c P) : bounded P := by
  have := s.width; have := s.offset
  exact ⟨2*a, fun x h => by have := d.rangeOK _ h; omega⟩

theorem onToe (h : toe a P = 1) : P (a+2) := by
  unfold toe at h
  rcases digit P (a+2) with ⟨_,d⟩|⟨_,_⟩
  · exact d
  omega

theorem edgePoint (v : edge a P=1) : ∃ x, rim a x ∧ P x := by
  unfold edge at v
  rcases digit P a with ⟨_,d⟩|⟨_,_⟩
  · exact ⟨a,⟨by omega,by omega⟩,d⟩
  rcases digit P (a+1) with ⟨_,d⟩|⟨_,_⟩
  · exact ⟨a+1,⟨by omega,by omega⟩,d⟩
  omega

theorem sameEdge (s : Size a c) (l : 2<x) (r : ¬rim a x) :
    edge a (cut a c P x) = edge a P := by
  have := s.width
  unfold rim at r
  unfold edge
  rw [bits (by omega),bits (by omega)]
  repeat' first | split | omega

theorem lessEdge (s : Size a c) (l : rim a x) (p : P x) :
    edge a (cut a c P x)+1 = edge a P := by
  have := s.width; have := s.offset
  unfold rim at l
  have b := bit1 p
  unfold edge
  rw [bits (by omega),bits (by omega)]
  have d : a=x ∨ a+1=x := by omega
  rcases d with rfl|rfl <;> repeat' first | split | omega

theorem sameToe (s : Size a c) (l : 2<x) (r : a+2≠x) :
    toe a (cut a c P x) = toe a P := by
  have := s.width
  unfold toe
  rw [bits (by omega),ite_eq_right r]

theorem goneToe (s : Size a c) : toe a (cut a c P (a+2)) = 0 := by
  have := s.width; have := s.offset
  unfold toe
  rw [bits (by omega),ite_eq_left rfl]

theorem lowerFlag (s : Size a c) (p : 3≤x) (q : x<a-3 ∨ a≤x) :
    ¬pin a x := by
  unfold pin
  have := s.offset
  omega

theorem cutO (s : Size a c) (d : Deck a c P) (h : low a c x) (p : P x) :
    Deck a c (cut a c P x) ∧ N c (cut a c P x) = N c P ∧
    O a c (cut a c P x)+1 = O a c P ∧ edge a (cut a c P x) = edge a P ∧
    Z a c (cut a c P x) = Z a c P ∧ toe a (cut a c P x)=toe a P := by
  have := s.width; have := s.offset
  obtain ⟨l,r⟩ := h
  exact ⟨d.after s (lowerFlag s (by omega) (by omega)),cPop (by omega) (by omega),
    dPop (by omega) l r p,sameEdge s (by omega) (by unfold rim; omega),
    cPop (by omega) (by omega),sameToe s (by omega) (by omega)⟩

theorem cutE (s : Size a c) (d : Deck a c P) (h : rim a x) (p : P x) :
    Deck a c (cut a c P x) ∧ N c (cut a c P x) = N c P ∧
    O a c (cut a c P x) = O a c P ∧ edge a (cut a c P x)+1 = edge a P ∧
    Z a c (cut a c P x) = Z a c P ∧ toe a (cut a c P x)=toe a P := by
  have := s.width; have := s.offset
  have l := h.1; have r := h.2
  exact ⟨d.after s (lowerFlag s (by omega) (by omega)),cPop (by omega) (by omega),
    stayO s (by omega),lessEdge s h p,cPop (by omega) (by omega),sameToe s (by omega) (by omega)⟩

theorem cutZ (s : Size a c) (d : Deck a c P) (h : zed a c x) (p : P x) :
    Deck a c (cut a c P x) ∧ N c (cut a c P x) = N c P ∧
    O a c (cut a c P x) = O a c P ∧ edge a (cut a c P x) = edge a P ∧
    Z a c (cut a c P x)+1 = Z a c P ∧ toe a (cut a c P x) = (if a+2=x then 0 else toe a P) := by
  have := s.width; have := s.offset
  obtain ⟨l,r⟩ := h
  exact ⟨d.after s (lowerFlag s (by omega) (by omega)),cPop (by omega) (by omega),
    stayO s (by omega),sameEdge s (by omega) (by unfold rim; omega),
    dPop (by omega) l r p,bits (by omega)⟩

theorem cutA (s : Size a c) (d : Deck a c P) (l : 3≤x) (r : x<c+1) (p : P x) :
    Deck a c (cut a c P x) ∧ N c (cut a c P x)+1 = N c P ∧
    O a c (cut a c P x) = O a c P ∧ edge a (cut a c P x) = edge a P ∧
    toe a (cut a c P x)=toe a P := by
  have := s.width; have := s.offset
  exact ⟨d.after s (lowerFlag s (by omega) (by omega)),nStep s l r p,
    cPop (by omega) (by omega),sameEdge s (by omega) (by unfold rim; omega),sameToe s (by omega) (by omega)⟩

end
end Rim
