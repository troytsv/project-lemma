import CoastPassWeave
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Strand
open Narrow

theorem limits (w:n+5<a) (l:10≤n) (b:4≤v ∧ v≤n-4 ∧ v%2=0) (h:hinge a n v x y):
    3≤x ∧ x<y ∧ y≤a ∧ x<n ∧ (y<n ∨ y=a) := by
  rcases h with r|r|r <;> omega

theorem clean (e₀:n%2=0) (w:n+5<a) (l:10≤n) (b:4≤v ∧ v≤n-4 ∧ v%2=0)
    (h:hinge a n v x y) (e:hinge a n v i j) : (i≠x ∧ i≠y ↔ j≠x ∧ j≠y) := by
  rcases h with r|r|r <;> rcases e with s|s|s <;> omega

variable (s:Bounds a c k n) (p:Weave a c k n v P)
include s p

theorem Weave.advance (h:hinge a n v x y) (q:P (3*a+x)) :
    Weave a c k n v (duo a c P (3*a+x) (3*a+y)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have y':=(p.pair x y h).mp q
  have :=limits (by omega) s.l p.idx h
  let R:=duo a c P (3*a+x) (3*a+y)
  have eq (z) (l:z≤a) : R (3*a+z) ↔ P (3*a+z) ∧ z≠x ∧ z≠y:=by
    unfold R duo cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
  refine ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),p.idx,
    (eq 0 (by omega)).mpr ⟨p.q0,by omega⟩,(eq 1 (by omega)).mpr ⟨p.q1,by omega⟩,
    fun z=>p.no2 z.1.1,fun z=>p.nov z.1.1,fun z=>p.pen z.1.1,
    fun i l u=>(eq i (by omega)).mpr ⟨p.hi i l u,by omega⟩,?_,?_,?_⟩
  · intro i j g
    have t:=p.pair i j g
    have :=limits (by omega) s.l p.idx g
    change R _ ↔ R _
    rw [eq _ (by omega),eq _ (by omega),t]
    exact and_congr_right fun _=>clean s.e (by omega) s.l p.idx h g
  · intro z b;unfold duo cut D;rw [p.top _ b];omega
  unfold duo
  rw [←toggle (by omega) (by omega) (show cut a c P (3*a+x) (3*a+y) from
    ⟨y',by unfold D;omega⟩) c,←toggle (by omega) (by omega) q c]
  have :=p.d;omega

omit s p in
theorem Weave.loss (s:Bounds a c k n) (p:Weave a c k n v P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction t:count P (5*a) using Nat.strongRecOn generalizing P with
  | ind m ih =>
    have :=p.idx
    have go {i j} (h:hinge a n v i j) (l:P (3*a+i)) : Answer a c P (3*a+i) (3*a+j) :=by
      have w:=p.advance s h l
      have py:=(p.pair i j h).mp l
      have :=limits (by omega) s.l p.idx h
      have dec:=size_down (Q:=duo a c P (3*a+i) (3*a+j)) (fun _ p=>p.1.1) l
        (fun z=>z.1.2 (.inl rfl)) (5*a) (by omega)
      exact ⟨l,⟨py,by unfold D;omega⟩,ih _ (t ▸ dec) w rfl⟩
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,l,g⟩
    by_cases u:x≤3*a
    · exact Narrow.allLow s p.f p.q0 p.q1 (p.hi _ (by omega) (by omega)) _ u ⟨l,g⟩
    by_cases u:4*a<x
    · rcases (p.top x u).mp l with rfl|rfl
      · exact ((p.mid s (i:=n) (by omega) (by omega)).flip (by unfold D;omega)).reject ⟨l,g⟩
      exact ((p.tip s).flip (by unfold D;omega)).reject ⟨l,g⟩
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    by_cases e:i=1
    · subst i;exact (p.tip s).reject ⟨l,g⟩
    by_cases b:n≤i ∧ i<a
    · exact (p.mid s b.1 b.2).reject ⟨l,g⟩
    have :i≠2:=fun q=>p.no2 (q ▸ l)
    have :i≠v:=fun q=>p.nov (q ▸ l)
    have :i≠n-2:=fun q=>p.pen (q ▸ l)
    obtain ⟨j,r⟩:∃ j,hinge a n v i j ∨ hinge a n v j i:=by
      by_cases c:i=a
      · exact ⟨v-1,.inr (.inl ⟨rfl,by omega⟩)⟩
      by_cases c:i=v-1
      · exact ⟨a,.inl (.inl ⟨by omega,rfl⟩)⟩
      by_cases c:i=n-1
      · exact ⟨n-3,.inr (.inr (.inl ⟨rfl,by omega⟩))⟩
      by_cases c:i=n-3
      · exact ⟨n-1,.inl (.inr (.inl ⟨by omega,rfl⟩))⟩
      by_cases c:i%2=1
      · exact ⟨i+1,.inl (.inr (.inr (by omega)))⟩
      exact ⟨i-1,.inr (.inr (.inr (by omega)))⟩
    rcases r with w|w
    · exact (go w l).reject ⟨l,g⟩
    have nd : ¬D a c (3*a+i) (3*a+j):=by have :=limits (by omega) s.l p.idx w;unfold D;omega
    exact ((go w ((p.pair _ _ w).mpr l)).flip nd).reject ⟨l,g⟩
#print axioms Weave.loss
end Strand
end
end Screen.Coast
