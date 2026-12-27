import NearLineMiddleAnchorGapMirror
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

def Many (a : Nat) (Q : Board) := ∃ z, Q z ∧ 2*a+3≤z

theorem play (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (sl : ShortLaw a c) (pl : ProtectedLaw a c) (f : Node a c l v P)
    (small : ∀ Q, Node a c l v Q → Changes a c P Q → v=0 → l=1 →
      ∀ y, 0<y → y<c-2 → T a Q y%2=0 → won a c (cut a c Q (a+y)))
    (last : ∀ Q, Node a c l v Q → Changes a c P Q → won a c (cut a c Q (2*a-1))) :
    Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos; have := f.top; have := f.odd; have := f.mode
  refine solve (fun Q=>Node a c l v Q ∧ Changes a c P Q) ?_
    ⟨f,fun _ _ => Iff.rfl,(fun _ _ _ _ n p=>⟨n,p⟩),fun _ _ => Iff.rfl⟩
  rintro Q ⟨h,g⟩
  refine ⟨fun z p=> by have := h.roof _ p;omega,
    LowC.lowQuiet s ll hl h.toFrame h.b0 (fun _ => h.pen s) h.low,?_⟩
  intro i b p
  by_cases e : 2*a≤i
  · exact .inl (meetC s hh h.toFrame h.roof h.eb (h.total s) h.b0 h.c0 e p)
  by_cases z : i=a
  · subst i
    have n : above a (cut a c Q a)+1=above a Q := dPop (by omega) (by omega) (by omega) p
    have := h.eb
    exact .inl (oddPure s ll hl (h.toFrame.keep (by omega)) (by omega)
      (fun z p => by have := h.roof z p.1;have := p.2; unfold D at this; omega))
  by_cases t : i=2*a-1
  · subst i;exact .inl (last _ h g)
  have ai : a<i := by omega
  by_cases empty : v=2 ∧ ¬Many a Q
  · have w := h.small s sl empty.1 (fun z p=>Nat.lt_of_not_ge (fun n=>empty.2 ⟨_,p,n⟩))
    exact .inl (fun q => (recursion.mp w).2 ⟨i,p,q⟩)
  have many : v=2 → Many a Q :=
    fun x=>Classical.byContradiction (fun no=>empty ⟨x,no⟩)
  clear empty
  by_cases r : i<a+(c-2)
  · by_cases d : 1<l ∨ v=2
    · exact .inl (h.hit (i:=i) s ll hl hh sl many d ai (.inl r) p)
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le b
    by_cases m : T a Q y%2=0
    · exact .inl (small Q h g (by omega) (by omega) y (by omega) (by omega) m)
    exact .inl (LowC.hitLow s ll h.toFrame h.low (by omega) (Guarded.lastH s (h.last s))
      (h.last s) (by omega) p h.b1 h.c0 (.inr (by omega)))
  by_cases top : i=2*a-2 ∧ Q (a+(c-3))
  · by_cases d : 1<l ∨ v=2
    · exact .inl (h.hit (i:=i) s ll hl hh sl many d ai (.inr top) p)
    let R := cut a c Q i
    have last' : R (2*a-1) := survives (h.last s) (by omega) (by omega)
    have u : U a R (c-3)=U a Q (c-3) := cPop (by omega) (by omega)
    have w : T a R (c-3)=T a Q (c-3) :=
      popEq (fun z l r=>⟨And.left,fun p=>survives p (by omega) (by omega)⟩)
    have x := flip top.2; rw [show c-3+1=c-2 by omega] at x
    have y : T a Q (c-2)=T a Q (c-3)+1 := by
      unfold T; rw [show 2*a+(c-2)=2*a+(c-3)+1 by omega,pop,
        ite_eq_left (show 2*a≤2*a+(c-3) by omega),bit1 (h.edge (by omega) (by omega))]
    have := h.low;have := h.even
    have v : goodAt a c off R (c-3) :=
      (ll R (h.toFrame.keep b) _ (by omega)).mpr ⟨by omega,by
        have n := Pen.singleton s (t:=c-3) (by omega) last'
          (fun z j u p=>by have := p.2; unfold D at this;omega)
        omega,.inr ⟨survives h.c0 (by omega) (by omega),by omega,
        Pen.singleton s (by omega) last' (fun z j u p=>by have := p.2;unfold D at this;omega),last'⟩⟩
    exact .inl (done v.1 v.2)
  by_cases good : pairs (cut a c Q i) (2*a+(c-2)) (2*a+k a c)
  · exact .inl (h.wide s ll hl hh pl (by omega) (by omega) p (fun d p=>top ⟨d,p⟩) good)
  obtain ⟨m,n,c'⟩ := h.mirror s (by omega) (by omega) p good
  exact .inr ⟨_,m,n,fun i d=>(c'.low i d).trans (g.low i d),
    fun j l u e p d => c'.center j l u e (g.center j l u e p d).1 (g.center j l u e p d).2,fun i d=>(c'.row i d).trans (g.row i d)⟩
end
end NearPass.Anchor.Gap
