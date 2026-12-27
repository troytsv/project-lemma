import GapPassArc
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
theorem Rack.slant (l:3≤x) (u:x<m) (o:x%2=1 ∧ x≤i ∨ x=i+1 ∧ i%2=1) :
    Answer a c P (3*a+x) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let T:=duo a c P (3*a+x) (4*a+1)
  have low (z) (u:z<a) : T (3*a+z) ↔ P (3*a+z) ∧ z≠x:=by
    unfold T duo cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
  have top (z) (l:4*a<z) : T z ↔ (4*a+2≤z ∧ z<4*a+min i x) ∨ z=4*a+k+n:=by
    unfold T duo cut D
    by_cases g:z≤5*a
    · rw [p.top _ (by omega) g];omega
    exact iff_of_false (by intro h;have :=p.cap _ h.1.1;omega) (by omega)
  have yn:T (4*a+k+n):=(top _ (by omega)).mpr (by omega)
  refine ⟨p.first _ u,⟨(p.top _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,
    Narrow.bothOddBound s (P:=T) (CrestPass.kept s.toSize p.f (by omega) (by omega))
    ((low _ (by omega)).mpr ⟨p.first 0 (by omega),by omega⟩)
    ((low _ (by omega)).mpr ⟨p.first 1 (by omega),by omega⟩) ?_
    ⟨n-1,by omega,by omega,fun t=>p.gap t.1.1⟩
    ⟨2,by omega,by omega,rfl,(top _ (by omega)).mpr (by omega),by intros;omega⟩ ?_ ?_
    (Narrow.oddPlus (by omega) (by omega) (p.first x u) (by omega) p.d c)
    (.inr fun j l r=>(low _ (by omega)).mpr ⟨p.upper _ (by omega) (by omega),by omega⟩)⟩
  · intro y v;unfold Narrow.segment
    by_cases w:y≤4*a
    · exact .inl w
    have :=(top _ (by omega)).mp v;omega
  · rw [Narrow.Tandem.stripCount T (by omega:4*a+2≤4*a+2) (by omega:4*a+2≤4*a+min i x) (by omega)
      (by intro j l r;rw [top _ (by omega)];omega)];omega
  rw [popSingle (by omega) (by omega) yn (by intro z l u h;have :=(top _ (by omega)).mp h;omega)]

theorem Rack.cross (l:1≤x) (u:x<m) (d:x≠i) (w:n≤t) (v:t<a) (c':x=1 ∨ t=n+x) :
    Answer a c P (3*a+t) (4*a+x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let T:=duo a c P (3*a+t) (4*a+x)
  have qt:=p.upper t w (by omega)
  have q (z) (e:z≤a) : T (3*a+z) ↔ P (3*a+z) ∧ z≠t := by
    unfold T duo cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
  have cap (z) (h:T z) : z≤4*a ∨ (4*a+1≤z ∧ z<4*a+m ∧ z≠4*a+x):=by
    by_cases r:z≤4*a
    · exact .inl r
    by_cases l:z≤5*a
    · have :=(p.top _ (by omega) l).mp h.1.1;unfold T duo cut D at h;omega
    have :=p.cap _ h.1.1;unfold T duo cut D at h;omega
  have low:Room a c (3*a) T:=CrestPass.kept s.toSize p.f (by omega) (by omega)
  have z0:=(q 0 (by omega)).mpr ⟨p.first _ (by omega),by omega⟩
  have z1:=(q 1 (by omega)).mpr ⟨p.first _ (by omega),by omega⟩
  have few:pop (CrestPass.hole a T) (n+1) (k+1)≤2:=by
    apply maxTwo (i:=t) (j:=t)
    intro z l r h;unfold CrestPass.hole at h;rw [q z (by omega),and_iff_right (p.upper _ (by omega) (by omega))] at h;omega
  have debt:even a T:=Narrow.oddPlus (by omega) (by omega) qt (by omega) p.d c
  have card:pop T (4*a+1) (4*a+n+1)%2=0:=by
    have g:=popDrop (P:=P) (Q:=T) (by omega:4*a+1≤4*a+x) (by omega:4*a+x<4*a+n+1)
      ((p.top _ (by omega) (by omega)).mpr (by omega)) (by
        intro z j r;unfold T duo cut D;rw [p.top _ (by omega) (by omega)];omega)
    rw [holeCount P (t:=4*a+m) (i:=4*a+i) (by omega) (by omega) (by omega)
      (by intro z j r;rw [p.top _ (by omega) (by omega)];omega)] at g
    split at g <;> omega
  refine ⟨qt,⟨(p.top _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,?_⟩
  change Loss a c off T
  rcases c' with rfl|g
  · refine Narrow.xEven s low z0 z1 (fun z h=>by have :=cap _ h;omega) ?_ debt few
    rw [Rim.popAdd _ (j:=4*a+2) (by omega) (by omega),
      pop0 (r:=4*a+2) (by intro z l r h;have :=cap _ h;omega)] at card;omega
  refine Narrow.xMatch s low z0 z1 ?_ (fun z h=>by have :=cap _ h;omega) card debt few
  rw [show 4*a=3*a+a by omega,Nat.add_assoc (3*a) k n,q _ (by omega),q _ (by omega)]
  exact iff_of_true ⟨p.upper _ (by omega) (by omega),by omega⟩ ⟨p.upper _ (by omega) (by omega),by omega⟩

#print axioms Rack.slant
#print axioms Rack.cross
end
end Screen.Coast.Wing.BPos.Arc
