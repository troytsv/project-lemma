import GapPassArcCross
namespace Screen.Coast.Wing.BPos.Arc
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2700000
set_option maxRecDepth 5000
open Narrow GapPass.Pivot
variable {m:Nat}

variable (s:Bounds a c k n) (p:Rack a c k n i m P)
include s p
theorem Rack.pair (l:i<x) (r:x<n-1) (q:P (3*a+x)) (w:x≠i+1 ∨ i%2=0) :
    ∃ y v, cut a c P (3*a+x) (3*a+y) ∧
      Rack a c k n i v (duo a c P (3*a+x) (3*a+y)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  obtain ⟨j,y,g,py⟩ : ∃ j y, (i<j ∧ j<n-1 ∧ j%2=1 ∧
      (x=j ∧ y=j+1 ∨ x=j+1 ∧ y=j)) ∧ P (3*a+y) := by
    by_cases o:x%2=1
    · exact ⟨x,x+1,by omega,(p.pairs _ l r o).mp q⟩
    refine ⟨x-1,x-1,by omega,(p.pairs (x-1) (by omega) (by omega) (by omega)).mpr ?_⟩
    rwa [show x-1+1=x by omega]
  let T:=duo a c P (3*a+x) (3*a+y)
  have pc:cut a c P (3*a+x) (3*a+y):=⟨py,by unfold D;omega⟩
  have low (b) (v:b≤a) : T (3*a+b) ↔ P (3*a+b) ∧ b≠j ∧ b≠j+1:=by
    unfold T duo cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
  refine ⟨y,min j m,pc,show Rack a c k n i (min j m) T from
    ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),by omega,
    fun b v=>(low _ (by omega)).mpr ⟨p.first _ (by omega),by omega⟩,
    fun t=>p.gap t.1.1,fun b v r=>(low _ r).mpr ⟨p.upper _ v r,by omega⟩,
    ?_,?_,fun z h=>p.cap _ h.1.1,?_,?_⟩⟩
  · intro b l r o
    rw [low _ (by omega),low _ (by omega),p.pairs _ l r o]
    exact and_congr_right fun _=>by omega
  · intro z l r;unfold T duo cut D;rw [p.top z l r];omega
  · rw [popEq (Q:=P) (by
      intro z l r;unfold T duo cut;rw [and_iff_left (by unfold D;omega),and_iff_left (by unfold D;omega)])]
    exact p.be
  unfold T duo;rw [←Narrow.toggle (by omega) (by omega) pc c,←Narrow.toggle (by omega) (by omega) q c]
  have :=p.d;omega

theorem Rack.high (lx:5*a<x) (ly:5*a<y) (px:P x) (py:P y) (ne:y≠x) :
    Rack a c k n i m (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have r:=p.cap x px;have u:=p.cap y py
  have pc:cut a c P x y:=⟨py,by unfold D;omega⟩
  have eq (z) (v:z≤5*a):duo a c P x y z ↔ P z:=by
    unfold duo cut;rw [and_iff_left (by unfold D;omega),and_iff_left (by unfold D;omega)]
  refine ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),p.idx,
    fun j l=>(eq _ (by omega)).mpr (p.first _ l),fun t=>p.gap t.1.1,
    fun j l r=>(eq _ (by omega)).mpr (p.upper _ l r),?_,fun z l r=>(eq _ r).trans (p.top z l r),
    fun z h=>p.cap z h.1.1,?_,?_⟩
  · intro z j l r;rw [eq _ (by omega),eq _ (by omega)];exact p.pairs z j l r
  · have d:=popDrop (P:=P) (Q:=cut a c P x) (by omega : 5*a+1≤x) r px (by
      intro z j w;unfold cut D;exact and_congr_right fun _=>by omega)
    have g:=popDrop (P:=cut a c P x) (Q:=duo a c P x y) (by omega : 5*a+1≤y) u pc
      (by intro z j w;exact and_congr_right fun _=>by unfold D;omega)
    have :=p.be;omega
  rw [popEq (Q:=CrestPass.hole a P) (by intro j l r;exact not_congr (eq _ (by omega)))]
  exact p.d

#print axioms Rack.pair
#print axioms Rack.high
end
end Screen.Coast.Wing.BPos.Arc
