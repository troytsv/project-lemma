import GapPassBlock
import GapPassStitchPlay
import CoastPassIslandFinal
namespace Screen.Coast.Wing.BPos.Arc
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2700000
set_option maxRecDepth 5000
open Narrow GapPass.Pivot
variable {m:Nat}

structure Rack (a c k n i m:Nat) (P:Board) : Prop where
  f:Room a c (3*a) P
  idx:2≤i ∧ i<m ∧ m<n ∧ m%2=1
  first:∀ j, j<m → P (3*a+j)
  gap:¬P (3*a+(n-1))
  upper:∀ j,n≤j → j≤a → P (3*a+j)
  pairs:∀ j, i<j → j<n-1 → j%2=1 → (P (3*a+j) ↔ P (3*a+(j+1)))
  top:∀ z,4*a≤z → z≤5*a → (P z ↔ (z<4*a+m ∧ z≠4*a+i) ∨ z=4*a+k+n)
  cap:∀ z,P z → z<5*a+i
  be:pop P (5*a+1) (5*a+i)%2=0
  d:pop (CrestPass.hole a P) 1 (a+1)%2=1

variable (s:Bounds a c k n) (p:Rack a c k n i m P)
include s p
theorem Rack.low (l:2≤x) (u:x≤i) (e:x%2=0) :
    Answer a c P (3*a+x) (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let T:=duo a c P (3*a+x) (4*a)
  have q (j) (u:j<a) : T (3*a+j) ↔ P (3*a+j) ∧ j≠x:=by
    unfold T duo cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
  have px:=p.first x (by omega)
  have py:cut a c P (3*a+x) (4*a):=⟨(p.top _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩
  refine ⟨px,py,GapPass.Pivot.Edge.loss s (P:=T) (v:=x) (b:=x)
    ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),by omega,
      ⟨fun t=>t.1.2 (.inl rfl),?_,?_⟩,fun j v=>(q _ (by omega)).mpr ⟨p.first _ (by omega),by omega⟩,
      fun t=>t.1.2 (.inl rfl),fun t=>p.gap t.1.1,
      fun j v r=>(q _ r).mpr ⟨p.upper _ v (by omega),by omega⟩,?_,?_⟩⟩
  · intro j l r o;rw [q _ (by omega),q _ (by omega)]
    exact iff_of_true ⟨p.first _ (by omega),by omega⟩ ⟨p.first _ (by omega),by omega⟩
  · intro j l r o;rw [q _ (by omega),q _ (by omega)]
    by_cases g:i<j
    · rw [p.pairs j g r o];exact and_congr_right fun _=>by omega
    exact iff_of_true ⟨p.first _ (by omega),by omega⟩ ⟨p.first _ (by omega),by omega⟩
  · intro z v;unfold T duo cut D
    by_cases h:z≤5*a
    · rw [p.top _ v h];omega
    exact iff_of_false (by intro g;have :=p.cap _ g.1.1;omega) (by omega)
  unfold T duo
  rw [←Narrow.toggle (by omega) (by omega) py c,←Narrow.toggle (by omega) (by omega) px c]
  have :=p.d;omega

theorem Rack.one : Answer a c P (3*a+1) (4*a+k+n):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let T:=duo a c P (3*a+1) (4*a+k+n)
  have q (z) (e:z≤a) : T (3*a+z) ↔ P (3*a+z) ∧ z≠1 := by
    unfold T duo cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
  have cap (z) (h:T z):z≤4*a:=by
    by_cases l:z≤4*a
    · exact l
    by_cases g:z≤5*a
    · have :=(p.top _ (by omega) g).mp h.1.1;unfold T duo cut D at h;omega
    unfold T duo cut D at h;omega
  have d:=p.first 1 (by omega)
  refine ⟨d,⟨(p.top _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,
    DuoPass.FifthHigh.paired s (P:=T) (CrestPass.kept s.toSize p.f (by omega) (by omega))
    ((q 0 (by omega)).mpr ⟨p.first 0 (by omega),by omega⟩) (fun t=>t.1.2 (.inl rfl))
    (fun _ l u=>(q _ (by omega)).mpr ⟨p.upper _ (by omega) (by omega),by omega⟩) (fun _ t r=>by have :=cap _ t;omega)
    (Narrow.oddPlus (by omega) (by omega) d (by omega) p.d c)
    ?_ ?_ (fun t=>by have :=cap _ t;omega)⟩
  · rw [pop0 (by intro z l u t;have :=cap _ t;omega)]
  rw [show 4*a=3*a+a by omega,q _ (by omega),q _ (by omega)]
  exact iff_of_true ⟨p.upper _ (by omega) (by omega),by omega⟩ ⟨p.upper _ (by omega) (by omega),by omega⟩

#print axioms Rack.low
#print axioms Rack.one
end
end Screen.Coast.Wing.BPos.Arc
