import GapPassBridgeSettle
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 2700000
set_option maxRecDepth 5000

open CrestPass

namespace Bridge
open Pivot
variable {v b : Nat}

variable (s:Bounds a c k n) (p:Crest a c k n b P)
include s p

theorem Crest.exit (l:n≤i) (u:i<a) (w:1≤x) (r:x<b) (g:x=1 ∨ i=k+n) :
    Answer a c P (3*a+i) (4*a+x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let T:=duo a c P (3*a+i) (4*a+x)
  have z:=p.upper _ l u
  have eq (j) (e:j≤4*a): T j ↔ P j ∧ j≠3*a+i:=by
    unfold T duo cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
  have top (j) (e:4*a<j) : T j ↔ j<4*a+b ∧ j≠4*a+x:=by
    unfold T duo cut D;rw [p.top _ (by omega)];omega
  have f:Room a c (3*a) T:=CrestPass.kept s.toSize p.f (by omega) (by omega)
  have z0:=(eq (3*a) (by omega)).mpr ⟨p.first 0 (by omega),by omega⟩
  have z1:=(eq (3*a+1) (by omega)).mpr ⟨p.first 1 (by omega),by omega⟩
  have d:pop (CrestPass.hole a T) 1 (a+1)%2=0:=by
    rw [popEq (Q:=CrestPass.hole a (cut a c P (3*a+i))) (by
      intro z j w;unfold CrestPass.hole;apply not_congr;exact and_iff_left (by unfold D;omega)),
      ←Narrow.toggle (a:=a) (by omega) (by omega) z c];have :=p.odd;omega
  have few:pop (CrestPass.hole a T) (n+1) (k+1)≤2:=by
    apply maxTwo (i:=i) (j:=i)
    intro j l u h;unfold CrestPass.hole at h
    rw [eq _ (by omega),and_iff_right (p.upper _ (by omega) (by omega))] at h;omega
  refine ⟨z,⟨(p.top _ (by omega)).mpr (by omega),by unfold D;omega⟩,?_⟩
  change Loss a c off T
  rcases g with rfl|g
  · refine Narrow.xEven s f z0 z1 ?_ ?_ d few
    · intro j q;by_cases v:4*a<j
      · have :=(top _ v).mp q;omega
      omega
    rw [Narrow.Tandem.stripCount T (by omega : 4*a+2≤4*a+2) (by omega : 4*a+2≤4*a+b)
        (by omega) (by intro j l w;rw [top _ (by omega)];omega)];omega
  refine Narrow.xMatch s f z0 z1 ?_ ?_ ?_ d few
  · rw [eq _ (by omega),eq _ (by omega),p.top _ (by omega)];omega
  · intro j q;by_cases v:4*a<j
    · have :=(top _ v).mp q;omega
    omega
  have h:=popDrop (P:=fun z=>z<4*a+b) (Q:=T) (show 4*a+1≤4*a+x by omega)
    (show 4*a+x<4*a+n+1 by omega) (by omega) (fun z l _=>top _ l)
  rw [Narrow.Tandem.stripCount (fun z=>z<4*a+b) (b:=4*a+1) (t:=4*a+b) (by omega) (by omega) (by omega)
    (by intros;omega)] at h
  omega


theorem Crest.one (l:4≤b) : ¬goodAt a c off P (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  rintro ⟨h,d⟩
  let W:=cut a c P (3*a+1)
  have v : W (4*a+k+n) := ⟨(p.top _ (by omega)).mpr (by omega),by unfold D;omega⟩
  have top (y) (u:W y) (l:4*a<y) : y=4*a+k+n := by
    have :=(p.top y (by omega)).mp u.1;have :=u.2;unfold D at this;omega
  refine Screen.DuoPass.FifthHigh.bend s
    ⟨p.f.toReady.keep s.toSize (by omega),fun _ l u=>⟨p.f.haveAt _ l u,by unfold D;omega⟩⟩
    ⟨p.first 0 (by omega),by unfold D;omega⟩ (fun t=>t.2 (.inl rfl))
    ⟨p.first 2 (by omega),by unfold D;omega⟩ ⟨p.first 3 (by omega),by unfold D;omega⟩
    (fun i l u=>⟨p.upper _ (by omega) (by omega),by unfold D;omega⟩)
    (fun t=>by have :=(p.top _ (by omega)).mp t.1;omega)
    v (fun y h l=>by have :=top y h l;omega) ?_ ?_ ⟨n-2,by omega,by omega,fun t=>p.links.gap t.1⟩ d
  · change pop (CrestPass.hole a _) _ _ %2=0
    rw [←Narrow.toggle (by omega) (by omega) h c]
    have :=p.odd;omega
  change pop W _ _ %2=1
  rw [popSingle (by omega) (by omega) v (by intro z l u b;exact top _ b (by omega))]

theorem Crest.slant (l:3≤x) (u:x<b) (o:x%2=1) : Answer a c P (3*a+x) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let T:=duo a c P (3*a+x) (4*a+1)
  have low (z) (u:z<a) : T (3*a+z) ↔ P (3*a+z) ∧ z≠x:=by
    unfold T duo cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
  have top (z) (l:4*a<z) : T z ↔ (4*a+2≤z ∧ z<4*a+x) ∨ z=4*a+k+n:=by
    unfold T duo cut D;rw [p.top _ (by omega)];omega
  have yn:T (4*a+k+n):=(top _ (by omega)).mpr (by omega)
  refine ⟨p.first _ u,⟨(p.top _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    Narrow.bothOddBound s (P:=T) (CrestPass.kept s.toSize p.f (by omega) (by omega))
    ((low _ (by omega)).mpr ⟨p.first 0 (by omega),by omega⟩)
    ((low _ (by omega)).mpr ⟨p.first 1 (by omega),by omega⟩) ?_
    ⟨b,by omega,by omega,fun t=>p.miss t.1.1⟩
    ⟨2,by omega,by omega,rfl,(top _ (by omega)).mpr (by omega),by intros;omega⟩ ?_ ?_
    (Narrow.oddPlus (by omega) (by omega) (p.first x u) (by omega) p.odd c)
    (.inr fun j l r=>(low _ (by omega)).mpr ⟨p.upper _ (by omega) (by omega),by omega⟩)⟩
  · intro y v;unfold Narrow.segment
    by_cases w:y≤4*a
    · exact .inl w
    have :=(top _ (by omega)).mp v;omega
  · rw [Narrow.Tandem.stripCount T (by omega:4*a+2≤4*a+2) (by omega:4*a+2≤4*a+x) (by omega)
      (by intro j l r;rw [top _ (by omega)];omega)];omega
  rw [popSingle (by omega) (by omega) yn (by intro z l u h;have :=(top _ (by omega)).mp h;omega)]

#print axioms Crest.exit
#print axioms Crest.one
#print axioms Crest.slant
end Bridge
end
end Screen.Coast.GapPass
