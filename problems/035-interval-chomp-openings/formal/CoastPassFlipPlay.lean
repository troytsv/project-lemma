import CoastPassFlip
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

namespace Pivot
variable {v b : Nat}

variable (s:Bounds a c k n) (p:Pre a c k n v b P)
include s p
theorem Pre.exit (l:n≤i) (u:i<a) (w:1≤x) (r:x<b) (g:x=1 ∨ i=k+1) :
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
  · rw [eq _ (by omega),eq _ (by omega)];exact iff_of_true ⟨p.a0,by omega⟩ ⟨by rw [Nat.add_assoc];exact p.upper _ (by omega) (by omega),by omega⟩
  · intro j q;by_cases v:4*a<j
    · have :=(top _ v).mp q;omega
    omega
  have h:=popDrop (P:=fun z=>z<4*a+b) (Q:=T) (show 4*a+1≤4*a+x by omega)
    (show 4*a+x<4*a+n+1 by omega) (by omega) (fun z l _=>top _ l)
  rw [Narrow.Tandem.stripCount (fun z=>z<4*a+b) (b:=4*a+1) (t:=4*a+b) (by omega) (by omega) (by omega)
    (by intros;omega)] at h
  omega

theorem Pre.pair (l:2≤x) (r:x<n-3) (q:P (3*a+x)) :
    ∃ y w, cut a c P (3*a+x) (3*a+y) ∧
     Pre a c k n v w (duo a c P (3*a+x) (3*a+y)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have xv:x≠v:=fun h=>p.st.1 (h ▸ q)
  have xb:x≠b:=fun h=>p.miss (h ▸ q)
  obtain ⟨j,g,d⟩ : ∃ j, (2≤j ∧ j+1<n-3) ∧
      (j<v ∧ j%2=0 ∨ v<j ∧ j%2=1) ∧ (x=j ∨ x=j+1) := by
    by_cases h:x%2=1 <;> by_cases z:x<v
    · exact ⟨x-1,by omega⟩
    · exact ⟨x,by omega⟩
    · exact ⟨x,by omega⟩
    exact ⟨x-1,by omega⟩
  have pair:P (3*a+j) ↔ P (3*a+(j+1)):=by
    rcases d.1 with h|h
    · exact p.st.2.1 j (by omega) h.1 h.2
    exact p.st.2.2 j h.1 (by omega) h.2
  have good:P (3*a+j) ∧ P (3*a+(j+1)):=by
    rcases d.2 with rfl|rfl
    · exact ⟨q,pair.mp q⟩
    exact ⟨pair.mpr q,q⟩
  obtain ⟨y,kp,py⟩:∃ y, ((x=j ∧ y=j+1) ∨ (x=j+1 ∧ y=j)) ∧ P (3*a+y) := by
    rcases d.2 with h|h
    · exact ⟨_,.inl ⟨h,rfl⟩,good.2⟩
    exact ⟨_,.inr ⟨h,rfl⟩,good.1⟩
  let T:=duo a c P (3*a+x) (3*a+y)
  have pc:cut a c P (3*a+x) (3*a+y):=⟨py,by unfold D;omega⟩
  have lo (z) (u:z<a) : T (3*a+z) ↔ P (3*a+z) ∧ z≠j ∧ z≠j+1:=by
    unfold T duo cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
  have ne:j≠b:=fun h=>p.miss (h ▸ good.1)
  refine ⟨y,min b j,pc,show Pre a c k n v (min b j) T from
    ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),by omega,⟨fun h=>p.st.1 h.1.1,?_,?_⟩,
      (lo _ (by omega)).mpr ⟨p.near,by omega⟩,fun t=>p.pen t.1.1,
      ⟨⟨p.a0,by unfold D;omega⟩,by unfold D;omega⟩,
      fun z v=>(lo z (by omega)).mpr ⟨p.first z (by omega),by omega⟩,?_,fun h=>p.gap h.1.1,
      fun z l u=>(lo z u).mpr ⟨p.upper z l u,by omega⟩,?_,?_⟩⟩
  · intro z w u e
    rw [lo _ (by omega),lo _ (by omega),p.st.2.1 z w u e]
    exact and_congr_right fun _=>by omega
  · intro z w u e
    rw [lo _ (by omega),lo _ (by omega),p.st.2.2 z w u e]
    exact and_congr_right fun _=>by omega
  · by_cases h:b≤j
    · rw [show min b j=b by omega];exact fun h=>p.miss h.1.1
    rw [show min b j=j by omega,lo _ (by omega)];exact fun h=>h.2.1 rfl
  · intro z v;unfold T duo cut D;rw [p.top _ v];omega
  unfold T duo;rw [←Narrow.toggle (by omega) (by omega) pc c,←Narrow.toggle (by omega) (by omega) q c]
  have :=p.odd;omega

omit s p in
theorem Pre.loss (s:Bounds a c k n) (p:Pre a c k n v b P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction t:count P (5*a) using Nat.strongRecOn generalizing P b with
  | ind r ih =>
    have :=p.idx
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,l,d⟩
    by_cases h:x≤3*a
    · exact Narrow.allLow s p.f (p.first 0 (by omega)) (p.first 1 (by omega))
        (p.upper _ (by omega) (by omega)) _ h ⟨l,d⟩
    by_cases h:4*a<x
    · rcases (p.top x h).mp l with e|rfl
      · obtain ⟨y,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤x)
        exact ((Pre.exit s p (i:=k+1) (x:=y) (by omega) (by omega) (by omega) (by omega) (.inr rfl)).flip
          (by unfold D;omega)).reject ⟨l,d⟩
      exact ((Pre.last s p).flip (by unfold D;omega)).reject ⟨l,d⟩
    by_cases b:x=4*a
    · subst x;exact ((Pre.convert s p).flip (by unfold D;omega)).reject ⟨l,d⟩
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤x by omega)
    by_cases z:j=1
    · subst j;exact (Pre.last s p).reject ⟨l,d⟩
    by_cases q:n≤j
    · exact (Pre.exit s p (x:=1) q (by omega) (by omega) (by omega) (.inl rfl)).reject ⟨l,d⟩
    have : j≠n-1:=fun e=>p.gap (e ▸ l)
    have : j≠n-2:=fun e=>p.pen (e ▸ l)
    by_cases b:j=n-3
    · subst j;exact (Pre.convert s p).reject ⟨l,d⟩
    obtain ⟨y,w,m,g⟩:=Pre.pair s p (by omega) (by omega) l
    have dec:=size_down (Q:=duo a c P (3*a+j) (3*a+y)) (fun _ p=>p.1.1) l
      (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    exact (Interval.recursion.mp d).2 ⟨_,m,ih _ (t ▸ dec) g rfl⟩

#print axioms Pre.loss
end Pivot
end
end Screen.Coast.GapPass

