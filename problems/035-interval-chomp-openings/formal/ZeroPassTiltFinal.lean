import ZeroPassTiltEven
namespace Screen.DuoPass.FifthHigh.Slant
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open ZeroRead

def Last (a c k m : Nat) :=
  ∀ {P : Board} {j : Nat}, Shape a c k m P → hs a P%2=0 → Head a j P → j≤m-2 →
    (∀ i, m-2≤i → i≤m → P (3*a+i)) → ys a k P%2=0 → Loss a c off (cut a c P (3*a-1))

theorem Main.above (s : Bounds a c k m) (g : Main a c k m P) (r : Last a c k m)
    (l : 4*a<x) (p : P x) : Answer a c P x (3*a-1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  obtain ⟨o,b⟩:=g.cap _ p l
  obtain ⟨j,z⟩:=g.head
  obtain ⟨t,v⟩:=g.toShape.first s g.odd
  have :=v.limit s g.toShape
  have d : j≤m-2 := by
    apply Nat.le_of_not_gt;intro w
    exact z.holes _ (by omega) w (v.q s g.toShape (by omega) (by omega))
  have w:=g.toShape.keep s (x:=x) (by omega) (by omega) (by omega)
  refine ⟨p,⟨g.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,
    r w ?_ (j:=j) ⟨z.even,z.pos,⟨z.live,by unfold D;omega⟩,
       fun _ a b t=>z.holes _ a b t.1⟩ d
    (fun i l u=>⟨v.q s g.toShape (by omega) u,by unfold D;omega⟩) ?_⟩
  · unfold hs
    rw [popEq (Q:=CrestPass.hole a P)]
    · exact g.even
    intro i l u;apply not_congr;unfold cut;apply and_iff_left;unfold D;omega
  unfold ys
  have d:=popDrop (Q:=cut a c P x) (l:=4*a+k+1) (r:=5*a) (by omega) (by omega) p
    (by intro y l u;unfold cut;apply and_congr_right;intro _;unfold D;omega)
  have o:=g.odd;unfold ys at o;omega

theorem Main.loss (s : Bounds a c k m) (g : Main a c k m P) (r : Last a c k m) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind t ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,z⟩
    by_cases l:x=3*a-1
    · subst x
      obtain ⟨i,d⟩:=g.toShape.first s g.odd
      have :=d.pos;have :=d.limit s g.toShape
      exact ((g.above s r (by omega) d.mem).flip (by unfold D;omega)).reject ⟨p,z⟩
    by_cases v:x≤3*a
    · exact Slant.floor s g.f g.q0 g.q1 g.a0 (g.mid _ (by omega) (by omega))
        (fun _ p b=>(g.cap _ p b).1) v l ⟨p,z⟩
    by_cases b:4*a<x
    · exact (g.above s r b p).reject ⟨p,z⟩
    by_cases o:x=4*a
    · subst x
      exact ((g.middle s (by omega) (by omega) (g.mid k (by omega) (by omega))).flip
        (by unfold D;omega)).reject ⟨p,z⟩
    by_cases d:3*a+m<x ∧ x≤3*a+k
    · exact (g.middle s d.1 d.2 p).reject ⟨p,z⟩
    have w:=g.toShape.keep s (x:=x) (by omega) o (by omega)
    have e : hs a (cut a c P x)%2=1 := by
      unfold hs;rw [←Narrow.toggle (by omega) (by omega) p c]
      have :=g.even;unfold hs at this;omega
    by_cases e₁ : ys a k (cut a c P x)%2=0
    · exact (Interval.recursion.mp z).2 ⟨_,w.a0,w.finish s e e₁⟩
    rcases choose s w e (by omega) with u|⟨y,q,h⟩
    · exact (Interval.recursion.mp z).2 u
    have dec := size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
      (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    exact (Interval.recursion.mp z).2 ⟨y,q,ih _ (n ▸ dec) h rfl⟩

#print axioms Main.loss
end
end Screen.DuoPass.FifthHigh.Slant
