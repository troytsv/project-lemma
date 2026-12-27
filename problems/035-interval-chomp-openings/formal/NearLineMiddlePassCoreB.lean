import NearLineMiddlePassCore
namespace NearPass.Fold
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem Core.trialD (s : Size a c) (f : Core a c i P)
    (l : (c-2)+(c-1)<z) (r : z≤a-3) (j : 3*a≤x) (w : i=a-4 → x<3*a+i-1) :
    trial a c P z x ↔ 3*a+(z-(c-1))≤x ∧ x<3*a+min i z := by
  have := s.width;have := s.offset
  constructor
  · intro p
    have := f.span s (by omega) r p;omega
  exact fun d=>⟨f.fullD x (by omega) (by omega) w,by unfold D;omega⟩

theorem Core.countD (s : Size a c) (f : Core a c i P)
    (l : (c-2)+(c-1)<z) (r : z≤a-3) (w : i=a-4 → z≤i-1) :
    pop (trial a c P z) (3*a) (3*a+z)=min i z-(z-(c-1)) := by
  have := s.width;have := s.offset;have := f.lo
  have e : z-(c-1)≤i := by unfold k at this; omega
  rw [Gap.add _ (j:=3*a+(z-(c-1))) (by omega) (by omega),
    Gap.add _ (l:=3*a+(z-(c-1))) (j:=3*a+min i z) (by omega) (by omega),
    pop0 (l:=3*a) (by intro x j u p;have := f.span s (by omega) r p;omega),
    pop0 (l:=3*a+min i z) (by intro x j u p;have := f.span s (by omega) r p;omega),
    popfull (l:=3*a+(z-(c-1))) (fun _ _ _=>(f.trialD s l r (by omega) (by intro q;have := w q;omega)).mpr (by omega))]
  omega

theorem Core.block (s : Size a c) (f : Core a c i P)
    (l : (c-2)+(c-1)≤z) (r : z≤a-3)
    (frame : Frame a c Q) (h : ∀ x, Q x → trial a c P z x)
    (g : ∀ x, x<2*a+(c-2) → trial a c P z x → Q x) :
    (Loss a c off Q ↔ T a Q a%2=0 ∧ pop Q (3*a) (3*a+z)%2=0) := by
  have := s.width;have := s.offset;have := f.long s
  apply (common s).pt frame l r
  · intro j t
    exact ⟨fun q => fun e => (h _ q).2 (.inl (by omega)),fun e=>g _ (by omega)
      (survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega))⟩
  · exact fun j t=>g _ (by omega) ((f.trialC s l r (by omega) (by omega)).mpr (by omega))
  exact fun x p=>by have := f.span s l r (h x p);omega

theorem Core.blocked (s : Size a c) (f : Core a c i P)
    (l : (c-2)+(c-1)≤z) (r : z≤a-3) :
    ¬goodAt a c off P (a+z) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd;have := f.lo;have := f.hi;have := f.odd
  intro t
  obtain ⟨q,w⟩ := (f.block s l r (Q:=trial a c P z)
    (f.toFrame.keep (by omega)) (fun _ p=>p) (fun _ _ p=>p)).mp t.2
  have cnt := f.countC s l r
  have := show (i<z ∧ T a (trial a c P z) a+1=z) ∨ (z≤i ∧ T a (trial a c P z) a=z) from by
    split at cnt <;> omega
  have h := f.long s
  have j : (c-2)+(c-1)<z := by omega
  have e : i=a-4 → z≤i-1 := by omega
  have := f.countD s j r e
  have g : z-(c-1)≤i := by have := f.lo;unfold k at this;omega
  omega

end
end NearPass.Fold
