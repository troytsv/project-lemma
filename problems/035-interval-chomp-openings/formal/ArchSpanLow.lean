import ArchSpanPlain
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem lateTop (s : Data a c k n) (h : Plain a c k P) (o : w a k P%2=1) :
    ¬goodAt a c off P (hi a) := by
  have :=s.ranges
  obtain ⟨j,t⟩:=pickW o
  have :=t.high;have :=t.low
  obtain ⟨u,_,p⟩:=h.even s
  have q:=t.remains s.toSize t.high (Nat.le_refl _) p
  have b:=(takeV s.toSize (by omega : lo a k≤hi a) (Nat.le_refl _) p).2.2.2
  rw [ite_eq_left rfl] at b
  have :=h.sign o j t
  have bd:=h.top s
  obtain ⟨y,g,l,r,f⟩:=narrow s bd.toReady q (by omega)
  apply retaliate r
  have h₁:=q.remains s.toSize g (by omega) r
  have h₂:=(takeV s.toSize (by omega : lo a k≤y) (by omega) r).2.2.2
  rw [ite_eq_right (Nat.ne_of_lt l)] at h₂
  have :=h.odd
  have :=(lowerStroke s (by omega) (Nat.le_refl _) p).2
  have :=(lowerStroke s (by omega) (by omega) r).2
  have v:Bare a c k (cut a c (cut a c P (hi a)) y):=
    ⟨floorStep s bd.toRoom (by omega),fun _ u=>bd.bound _ u.1⟩
  exact (law s v).mpr (.inr ⟨by omega,.inr ⟨fun p=>p.1.2 (.inl rfl),by omega,_,h₁,by omega⟩⟩)

theorem Plain.onV (s : Data a c k n) (h : Plain a c k P) (l : lo a k≤x)
    (d : x≤hi a) (p : P x) : ¬goodAt a c off P x := by
  have :=s.ranges
  by_cases y:w a k (cut a c P x)%2=0
  · exact h.gone s l d p y
  by_cases t:x=hi a
  · subst x;rw [topV s.toSize p] at y;exact lateTop s h (by omega)
  obtain ⟨i,g⟩:=pickW (P:=cut a c P x) (a:=a) (k:=k) (by omega)
  have :=g.high;have :=g.low
  obtain ⟨u,_,m⟩:=h.even s
  obtain ⟨b,q,w₀,r⟩:=takeV s.toSize l d p
  rw [ite_eq_right t] at r
  by_cases o:i%2=0
  · exact spoil s h.toRoom l ⟨q,.inr ⟨b.mpr ⟨m,t⟩,by omega,i,g,by omega⟩⟩
  have ix:= (w₀ i g.low (by omega)).mp g.on
  have v:First a k P i:=⟨g.low,g.high,g.on.1,fun j l d p=>
    g.left j l d ((w₀ j l (by omega)).mpr ⟨p,by omega⟩)⟩
  have z:=h.exit.resolve_right (fun e=>o (e.2 i v))
  have f:cut a c P x (lo a k):=⟨h.full _ (Nat.le_refl _) (by omega),by unfold D;omega⟩
  apply retaliate f
  have bd:Bare a c k (cut a c (cut a c P x) (lo a k)):=by
    refine ⟨shared2 s h.toRoom l (Nat.le_refl _),?_⟩
    intro j p;have :=z _ p.1.1;have :=p.2;unfold D at this;omega
  have k₀:=g.clear s.toSize (Nat.le_refl _) g.low f
  obtain ⟨b₁,_,_,r₁⟩:=takeV s.toSize (Nat.le_refl _) (by omega) f
  rw [ite_eq_right (by omega)] at r₁
  have :=h.odd;have :=(lowerStroke s l d p).2
  have :=(lowerStroke s (Nat.le_refl _) (by omega) f).2
  exact (law s bd).mpr (.inr ⟨by omega,
    .inl ⟨b₁.mpr ⟨b.mpr ⟨m,t⟩,by omega⟩,by omega,by omega⟩⟩)
#print axioms Plain.onV
end Span
end
end Current.Wide.Arch

