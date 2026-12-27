import NearLineMiddleFringeFlexFront
import NearLineMiddleFringeNickLow
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Anchor.Reserve Switch
namespace Flex

theorem Arc.lowC (f:Arc a c r u P) (i) (v:i<k a c) : P (2*a+i) ↔ i<r:=by
  rw [f.row _ (by omega) (by omega)];omega

theorem Arc.cZero (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Arc a c r u P) (par:r%2=0) : won a c (cut a c P (2*a)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.pos;have :=f.top
  have n:=(f.count s).2
  have e:=f.even
  have p : P (2*a+(r-1)) := (f.lowC _ (by omega)).mpr (by omega)
  let Q := duo a c P (2*a) (2*a+(r-1))
  have f' : Frame a c Q := duoFrame f.toFrame (by omega) (by omega)
  have b : ∀ z, Q z → z<3*a := by
    intro z p; have := f.roof _ p.1.1; have := p.1.2; unfold D at this; omega
  have o : ∀ z, Q z → 2*a≤z → z<2*a+r ∨ 2*a+k a c+r≤z :=
    fun z p j => by
      by_cases v:z<2*a+k a c
      · exact .inl ((f.row _ j v).mp p.1.1)
      exact .inr (f.far _ (by omega) (b _ p) p.1.1).1
  have eq : above a Q=above a P := popEq (fun z j u =>
    duoSame (by omega) (by omega) (by omega) (by omega))
  have same : ∀ z, 2*a<z → z<2*a+(r-1) → Q z :=
    fun z j u => (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤z by omega)
      exact (f.lowC _ (by omega)).mpr (by omega))
  apply Hall.done (survives p (by omega) (by omega))
  apply Hall.band s ll hl (m:=r) (by omega) (P:=Q)
  refine ⟨⟨⟨f',b,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr
    (f.front 0 (by omega)),fun t => t.1.2 (.inl rfl)⟩,by omega,?_⟩,?_,o⟩
  · have t : T a Q a + 2 = T a P a :=
      duoCount ((f.lowC 0 (by omega)).mpr (by omega)) p (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) c
    have j : Hall.L a c P=r := by
      unfold Hall.L
      rw [Gap.add _ (j:=2*a+r) (by omega) (by omega),
        popfull (by intro z l v; obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l; exact (f.lowC _ (by omega)).mpr (by omega)),
        pop0 (l:=2*a+r) (by
          intro z l v p; obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤z by omega)
          have := (f.lowC _ (by omega)).mp p; omega)]
      omega
    have g : Hall.F a c P%2=0 := e
    rw [Hall.counts s P,j] at t; omega
  refine ⟨fun i => i-1,?_⟩
  intro i j u p e; dsimp only
  exact ⟨by omega,by omega,same _ (by omega) (by omega),by intros; omega⟩


theorem Arc.evenB (s:Size a c) (f:Arc a c r u P) (o:r%2=0)
    (l : a+2≤z) (v : z<2*a-1) (p : P z) (w : z<a+r → (z-a)%2=0) :
    won a c (cut a c P z) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.top
  have ll:=lowLaw s;have hl:=Table.highRule s;have hh:=(common s).hall
  have p' := (trimLo (a:=a) (c:=c) (by omega)).mpr p
  by_cases low : z<a+(c-2)
  · have q := f.stage.high.high (z:=a+2*(c-1)) s (by omega) (by omega)
    apply liftMove (y:=a+2*(c-1))
    · intro z h j p;unfold D;omega
    exact ⟨survives q (by omega) (by omega),anchor s ll hl hh
      (f.stage.core s o p' q (.inl ⟨l,low,rfl,rfl⟩) rfl (by omega))⟩
  by_cases mid : z<a+k a c
  · have q := f.stage.high.high (z:=2*a-2) s (by omega) (by omega)
    apply liftMove (y:=2*a-2)
    · intro z h j p;have :=f.far _ h j p;unfold D;omega
    exact ⟨survives q (by omega) (by omega),anchor s ll hl hh
      (f.stage.core s o p' q (.inr (.inr ⟨by omega,mid,rfl,rfl⟩)) rfl (by omega))⟩
  have q := f.stage.high.edge s
  have g := anchor s ll hl hh (f.stage.core s o q p'
    (.inr (.inl ⟨rfl,by omega,by omega,rfl⟩)) rfl (by omega))
  rw [swapped] at g
  apply liftMove (y:=a+(c-3))
  · intro z h j p;have :=f.far _ h j p;unfold D;omega
  exact ⟨survives q (by omega) (by omega),g⟩

end Flex
end
end NearPass.Index
