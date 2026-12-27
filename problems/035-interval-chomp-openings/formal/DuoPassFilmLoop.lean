import DuoPassFilmFree
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle


def EdgeLaw (a c k m : Nat) := ∀ {t : Nat} {P : Board}, Field a c k m 2 t P →
  ∀ (x : Nat), P x → (4*a+t≤x ∧ x≤4*a+k+t ∨ x=5*a) → ¬goodAt a c off P x

def HighLaw (a c k m : Nat) := ∀ {i t : Nat} {P : Board}, Field a c k m i t P →
  pop P (4*a+k+2) (5*a-1)%2=1 → ¬goodAt a c off P (4*a-1)

def HomeLaw (a c k m : Nat) := ∀ {i t : Nat} {P : Board}, Field a c k m i t P →
  Answer a c P (4*a) (5*a+k+t)

theorem Field.loss (s : Bounds a c k m) (g : GapLaw a c k m) (e:EdgeLaw a c k m)
    (d:HighLaw a c k m) (w:HomeLaw a c k m) (h : Field a c k m i t P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  induction v : count P (6*a) using Nat.strongRecOn generalizing i P with
  | ind n ih =>
  have :=h.it;have :=h.hi;have :=h.lo;have :=h.il;have :=h.ie
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,r⟩
  have z:=h.top x p
  by_cases u:x<4*a-1
  · exact h.below s g u ⟨p,r⟩
  by_cases u:x=4*a-1
  · subst x
    by_cases o:pop P (4*a+k+2) (5*a-1)%2=0
    · exact h.toBase.lastH s o ⟨p,r⟩
    exact d h (by omega) ⟨p,r⟩
  by_cases u:x=4*a
  · subst x;exact (w h).reject ⟨p,r⟩
  by_cases u:x=5*a+k+t
  · subst x;exact ((w h).flip (by unfold D;omega)).reject ⟨p,r⟩
  by_cases u:x=4*a+1
  · subst x;exact h.left s ⟨p,r⟩
  by_cases u:x=5*a+1
  · subst x;exact h.baseB s g ⟨p,r⟩
  by_cases u:4*a+t≤x ∧ x≤4*a+k+t ∨ x=5*a
  · by_cases b:i=2
    · subst i;exact e h x p u ⟨p,r⟩
    rcases u with ⟨l,u⟩|v
    · exact (h.strip s (by omega) l u).reject ⟨p,r⟩
    subst x;exact h.lowB s (by omega) g ⟨p,r⟩
  have aux {j y} (q:P y) (v0:¬D a c x y) (f:Field a c k m j t (duo a c P x y)) : False := by
    have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p (fun p=>p.1.2 (.inl rfl))
      (6*a) (by omega)
    exact (Interval.recursion.mp r).2 ⟨y,⟨q,v0⟩,ih _ (v ▸ dec) f rfl⟩
  by_cases l:5*a+2≤x
  · obtain ⟨y,m₁,m₂,q,b⟩:=h.twins.mate l (by omega) p h.ie
    have kp (z) (q:P z) (r:z≤5*a+1 ∨ z=5*a+k+t) : duo a c P x y z :=
      ⟨⟨q,by unfold D;omega⟩,by unfold D;omega⟩
    refine aux (j:=i) q (by unfold D;omega)
      ⟨h.keep s l (by omega) m₁ m₂ b,h.lo,h.it,h.hi,fun b p=>h.extra b p.1.1,
      fun z l u=>kp _ (h.belt z l u) (by omega),fun p=>h.stop p.1.1,kp _ h.b0 (by omega),
      kp _ h.anchor (by omega),fun _ p=>h.top _ p.1.1,?_⟩
    rw [popEq (Q:=P) (by intro z l u;exact ⟨fun p=>p.1.1,fun b=>kp _ b (by omega)⟩)]
    exact h.parity
  by_cases b:x<4*a+i
  · let j:=x-4*a-(x-4*a)%2
    let y:=if x=4*a+j then x+1 else x-1
    have b : x=4*a+j ∧ y=x+1 ∨ y=4*a+j ∧ x=y+1 := by unfold y j;split<;>omega
    have j0 : j%2=0 := by unfold j;omega
    have q:P y:=h.head y (by omega) (by omega)
    exact aux q (by unfold D;omega) (h.next s (j:=j) (by omega) (by omega) j0 p q
      (by omega) (.inr ⟨by omega,b⟩))
  have m : x≠4*a+i:=by rintro rfl;exact h.miss p
  have n : x≠4*a+k+(t+1):=by rintro rfl;exact h.stop p
  have f : Free a k i t x:=by unfold Free;omega
  obtain ⟨y,q,d,c₁⟩:=h.mate s p f
  exact aux q (by unfold Free at f c₁;unfold D;omega)
    (h.next s h.il (by omega) h.ie p q d (.inl ⟨rfl,f,c₁⟩))
#print axioms Field.loss
end
end Screen.DuoPass.Film
