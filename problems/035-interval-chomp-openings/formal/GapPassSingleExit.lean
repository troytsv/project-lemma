import GapPassSingleEdge
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass
variable {g b u v : Nat}

variable (s : Bounds a c k n) (p : Single a c k n g r b P)
include s p

theorem Single.leave (l : r<j) (u : j≤k+r+1) (h : 1≤i) (w : i<b) (caseX : i=1 ∨ j=n+1) :
    Answer a c P (3*a+j) (4*a+i) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.bound;have :=p.ev
  let T:=duo a c P (3*a+j) (4*a+i)
  refine ⟨p.band j l u,⟨(p.top i h).mpr (.inl w),by unfold D;omega⟩,?_⟩
  have ft:Room a c (3*a) T:=CrestPass.kept s.toSize p.f (by omega) (by omega)
  have q0:T (3*a):=⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩
  have q1:T (3*a+1):=⟨⟨p.q1,by unfold D;omega⟩,by unfold D;omega⟩
  have eq (z) (v:z≤4*a) : T z ↔ P z ∧ z≠3*a+j :=
    ⟨fun q=>⟨q.1.1,by have :=q.1.2;unfold D at this;omega⟩,
      fun q=>⟨⟨q.1,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have d:Narrow.even a T:=by
    have z:=Narrow.toggle (a:=a) (by omega) (by omega) (p.band j l u) c
    unfold Narrow.even
    rw [popEq (Q:=CrestPass.hole a (cut a c P (3*a+j))) (by
      intro z v b;unfold CrestPass.hole;exact not_congr (and_iff_left (by unfold D;omega)))]
    have :=p.holes;omega
  have vm (z) (v:n<z) (b:z≤k) : CrestPass.hole a T z ↔ z=j := by
    unfold CrestPass.hole;rw [eq _ (by omega),iff_true_intro (p.band _ (by omega) (by omega))]
    simp
  have few:pop (CrestPass.hole a T) (n+1) (k+1)≤2:=
    maxTwo (i:=j) (j:=j) (fun z l u q=>.inl ((vm z l (by omega)).mp q))
  have hi (z) (v : 4*a<z) : T z ↔ z<4*a+b ∧ z≠4*a+i := by
    obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a≤z by omega)
    unfold T duo cut D;rw [p.top x (by omega)];omega
  have e : pop T (4*a+1) (4*a+n-1)%2=0 := by
    have z:=popDrop (P:=fun z=>z<4*a+b) (Q:=T) (show 4*a+1≤4*a+i by omega)
      (show 4*a+i<4*a+n-1 by omega) (by omega) (fun z l _=>hi z l)
    rw [Rim.popAdd (fun z=>z<4*a+b) (j:=4*a+b) (by omega) (by omega),popfull (P:=fun z=>z<4*a+b) (by intros;omega),
      pop0 (P:=fun z=>z<4*a+b) (by intros;omega)] at z
    omega
  rcases caseX with rfl|rfl
  · refine Narrow.xEven (P:=T) s ft q0 q1 (fun y v=>?_) ?_ d few
    · by_cases l:y≤4*a
      · exact .inl l
      have :=(hi _ (by omega)).mp v;omega
    rw [Rim.popAdd _ (j:=4*a+n-1) (by omega) (by omega),
      pop0 (l:=4*a+n-1) (by intro z l r h;have :=(hi _ (by omega)).mp h;omega),Nat.add_zero]
    rw [Rim.popAdd _ (j:=4*a+2) (by omega) (by omega),
      pop0 (r:=4*a+2) (by intro z l r h;have :=(hi _ (by omega)).mp h;omega),Nat.zero_add] at e
    exact e
  refine boxLoss (P:=T) s ⟨ft,q0,q1,?_,d,Narrow.stock s few,e,?_⟩
  · intro z w;by_cases l:z≤4*a
    · omega
    have :=(hi _ (by omega)).mp w;omega
  rcases Single.tag s p with a₀|⟨z,x,_⟩
  · left;unfold aligned;rw [eq _ (by omega),eq _ (by omega),and_iff_left (by omega),and_iff_left (by omega)]
    exact a₀
  right
  refine ⟨?_,(eq _ (by omega)).mpr ⟨x,by omega⟩,popSingle (x:=n+1) (by omega) (by omega)
    ((vm _ (by omega) (by omega)).mpr rfl) (fun _ l r h=>(vm _ l (by omega)).mp h)⟩
  refine ⟨(eq _ (by omega)).mpr ⟨z.last,by omega⟩,fun p=>z.miss p.1.1,
    fun j l r=>(eq _ (by omega)).mpr ⟨z.hi _ l r,by omega⟩,
    fun j l r=>(eq _ (by omega)).mpr ⟨z.cap _ l r,by omega⟩,fun p=>z.slot p.1.1⟩
#print axioms Single.leave
end
end Screen.Coast.GapPass
