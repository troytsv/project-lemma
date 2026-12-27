import NearLineMiddleFringeFlexArc
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Anchor.Reserve Switch
namespace Flex

theorem Arc.keep (s : Size a c) (f : Arc a c r u P)
    (lx : a≤x ∧ x<a+r ∨ 3*a≤x) (ly : a≤y ∧ y<a+r ∨ 3*a≤y)
    (n : i≤r) (v : Stage a c i j (duo a c (trimF a c P) x y)) : Arc a c i j (duo a c P x y) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.top
  have eq : ∀ z,2*a+k a c≤z → z<3*a → (duo a c P x y z ↔ P z):=by
    intro z b t
    rw [duoEq]
    exact ⟨And.left,fun p=>by have :=f.far _ b t p;unfold D;exact ⟨p,by omega⟩⟩
  refine ⟨duoFrame f.toFrame (by omega) (by omega),by rw [trimDuo];exact v,by omega,
    fun z b t=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.full _ b t),?_,?_⟩
  · intro z b t p
    obtain ⟨l,d,m⟩:=f.far _ b t p.1.1
    refine ⟨by omega,d,?_⟩
    intro k v g
    by_cases h:k<r
    · omega
    exact m _ v (fun q=>g ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr q))
  unfold F;rw [popEq eq];exact f.even

theorem Arc.extra (s : Size a c) (f : Arc a c r u P)
    (n:u≠r) (e:z=a+(r-1) ∨ z=3*a+u) : Hall.Answer a c (Arcs a c) (cut a c P z) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.top
  have m:=f.keep s (x:=a+(r-1)) (y:=3*a+u)
    (.inl (by omega)) (.inr (by omega)) (by omega : r-1≤r) (f.stage.tagPair s n)
  obtain h|⟨d,w,p⟩:=f.stage.mode
  · contradiction
  rcases e with rfl|rfl
  · exact .inr ⟨_,⟨p.1,by unfold D;omega⟩,_,_,m⟩
  refine .inr ⟨a+(r-1),survives (f.front _ (by omega)) (by omega) (by omega),r-1,r-1,?_⟩
  change Arc a c (r-1) (r-1) (duo a c P (3*a+u) (a+(r-1)))
  rw [swapped];exact m

theorem Arc.opposite (s : Size a c) (f : Arc a c r u P)
    (l:2≤t) (v:t<r) (e:t%2≠r%2) : Hall.Answer a c (Arcs a c) (cut a c P (a+t)):=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.top
  by_cases g:t=r-1 ∧ u≠r
  · exact f.extra s g.2 (.inl (by omega))
  have m:=f.stage.mode
  have b:t=r-1 → u=r:=by omega
  obtain ⟨d,n⟩:=f.stage.run
  rcases n.trim (i:=3*a+(t-1)) (by omega) (by omega) with w|⟨x,_,_,_,_,q,p,h⟩
  · exact again (f.front (t-1) (by omega)) (f.front t v) (by omega) (by omega) (by omega)
      (.inr rfl) ⟨_,_,f.keep s (.inl (by omega)) (.inl (by omega)) (by omega : t-1≤r)
        (f.stage.cutPair s l v e b ⟨_,w⟩)⟩
  rw [show 3*a+(t-1)-1=3*a+(t-2) by omega] at p q
  exact .inr ⟨_,⟨h.1,by unfold D;omega⟩,_,_,f.keep s (.inl (by omega)) (.inr (by omega))
    (by omega : t≤r) (f.stage.cutSingle s l v e b ⟨_,q⟩ p)⟩

theorem Arc.out (s : Size a c) (f : Arc a c r u P)
    (l:2*a+k a c≤x) (b:x<y) (v:y<3*a) (p:P x) (q:P y) :
    Arc a c r u (duo a c P x y) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.top
  have z:trimF a c (duo a c P x y)=trimF a c P:=by
    rw [trimDuo];funext z;apply propext;rw [duoEq]
    refine ⟨And.left,fun h=>⟨h,?_⟩⟩
    have :=f.stage.roof _ h;have :=h.2;unfold D;omega
  refine ⟨duoFrame f.toFrame (by omega) (by omega),by rw [z];exact f.stage,f.top,
    fun z b t=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.full _ b t),?_,?_⟩
  · intro z b t p
    obtain ⟨l,d,m⟩:=f.far _ b t p.1.1
    exact ⟨l,d,fun i v g=>m _ v (fun q=>g ((duoSame (by omega) (by omega)
      (by omega) (by omega)).mpr q))⟩
  have n:F a c (duo a c P x y)+2=F a c P:=duoCount p q (by omega) l (by omega)
    (by omega) v (by omega) c
  have :=f.even;omega

end Flex
end
end NearPass.Index
