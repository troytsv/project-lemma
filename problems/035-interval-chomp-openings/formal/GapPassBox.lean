import GapPassSharpBase
import CoastPassXEven
import GapPassLift
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

def aligned (a k n : Nat) (P : Board) := P (4*a) ↔ P (3*a+k+n)
structure Box (a c k n : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q0 : P (3*a)
  q1 : P (3*a+1)
  cap : ∀ z, P z → z≤4*a+n-2
  d : Narrow.even a P
  stock : Narrow.reserve a k n P
  en : pop P (4*a+1) (4*a+n-1)%2=0
  tag : aligned a k n P ∨ (EndTag a k n P ∧ P (3*a+(n-3)) ∧ pop (CrestPass.hole a P) (n+1) (k+1)=1)

theorem EndTag.copy (s : Bounds a c k n) (b : EndTag a k n P)
    (h : ∀ z, 3*a+(n-2)≤z → z≤4*a → (R z ↔ P z)) : EndTag a k n R := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  exact ⟨(h _ (by omega) (by omega)).mpr b.last,mt (h _ (by omega) (by omega)).mp b.miss,
    fun _ l u=>(h _ (by omega) (by omega)).mpr (b.hi _ l u),
    fun _ l u=>(h _ (by omega) (by omega)).mpr (b.cap _ l u),
    mt (h _ (by omega) (by omega)).mp b.slot⟩

variable (s : Bounds a c k n) (b : Box a c k n P)
include s b

theorem Box.fire (l : 3*a+1<x) (u : x≤4*a) (p : P x)
    (w : (aligned a k n P ∧ x<3*a+k+n) ∨ (¬aligned a k n P ∧ x<3*a+(n-2))) :
    Answer a c P x (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let T:=duo a c P x (3*a+1)
  have ft : Room a c (3*a) T:=CrestPass.kept s.toSize b.f (by omega) (by omega)
  have q0:T (3*a):=⟨⟨b.q0,by unfold D;omega⟩,by unfold D;omega⟩
  have d : Narrow.even a T:=Narrow.two (by omega) u (by omega) (by omega) p b.q1 (by omega) b.d c
  have cap (z) (v : T z) : z≤4*a := by
    have :=b.cap _ v.1.1;have h:=v.2;unfold D at h;omega
  have eq (z) (l : x<z) (r : z≤4*a) : T z ↔ P z :=
    ⟨fun p=>p.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine ⟨p,⟨b.q1,by unfold D;omega⟩,?_⟩
  rcases w with ⟨a₁,w⟩|⟨v,w⟩
  · obtain ⟨j,l',r',t,q⟩:=b.stock x
    exact Narrow.bareAny (P:=T) s ft q0 cap
      (.inr (by rw [eq _ (by omega) (by omega),eq _ (by omega) (by omega)];exact a₁)) d
      ⟨j,l',r',⟨q,by unfold D;omega⟩,by unfold D;omega⟩
  obtain ⟨g,_,u⟩:=b.tag.resolve_left v
  refine sharp (P:=T) s ft q0 (fun p=>p.2 (.inl rfl)) cap d (g.copy s (fun _ l r=>eq _ (by omega) r)) (.inl ?_)
  rw [popEq (Q:=CrestPass.hole a P) (by intro z v r;unfold CrestPass.hole;rw [eq _ (by omega) (by omega)])]
  exact u

theorem Box.upper (l : 4*a<x) (u : 4*a<y) (p : P x) (q : P y) (ne : x≠y) :
    Box a c k n (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have i:=b.cap _ p;have j:=b.cap _ q
  obtain ⟨e,_,m⟩:=Narrow.upperPair l (by omega) u (by omega) p q ne c
  refine ⟨CrestPass.kept s.toSize b.f (by omega) (by omega),(e _ (by omega)).mpr b.q0,(e _ (by omega)).mpr b.q1,
    fun _ p=>b.cap _ p.1.1,?_,?_,?_,?_⟩
  · unfold Narrow.even
    rw [popEq (Q:=CrestPass.hole a P) (by intro z v r;unfold CrestPass.hole;rw [e _ (by omega)])]
    exact b.d
  · intro t;obtain ⟨j,l,u,h,v⟩:=b.stock t
    exact ⟨j,l,u,h,(e _ (by omega)).mpr v⟩
  · have :=b.en;have :=m (4*a+1) (4*a+n-1) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  rcases b.tag with g|⟨g,r,h⟩
  · left;unfold aligned;rw [e _ (by omega),e _ (by omega)];exact g
  right
  refine ⟨g.copy s (fun _ _=>e _),(e _ (by omega)).mpr r,?_⟩
  rw [popEq (Q:=CrestPass.hole a P) (by intro z v r;unfold CrestPass.hole;rw [e _ (by omega)])]
  exact h

theorem Box.high (l : 3*a+(n-1)≤x) (u : x<4*a) (p : P x) (q : P (4*a))
    (t : x=3*a+k+n ∨ ¬P (3*a+k+n)) : Box a c k n (duo a c P x (4*a)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  refine ⟨CrestPass.kept s.toSize b.f (by omega) (by omega),
    ⟨⟨b.q0,by unfold D;omega⟩,by unfold D;omega⟩,⟨⟨b.q1,by unfold D;omega⟩,by unfold D;omega⟩,
    fun _ p=>b.cap _ p.1.1,
    Narrow.two (by omega) (by omega) (by omega) (by omega) p q (by omega) b.d c,?_,?_,.inl ?_⟩
  · by_cases w : aligned a k n P
    · intro t'
      obtain ⟨j,l',u',n',p'⟩:=b.stock t'
      have v:=t.resolve_right (fun g=>g (w.mp q))
      exact ⟨j,l',u',n',⟨p',by unfold D;omega⟩,by unfold D;omega⟩
    obtain ⟨_,_,h⟩:=b.tag.resolve_left w
    refine Narrow.stock s ?_
    by_cases g : 3*a+n<x ∧ x≤3*a+k
    · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
      have d:=popDrop (r:=k+1) (P:=CrestPass.hole a (duo a c P (3*a+j) (4*a))) (Q:=CrestPass.hole a P)
        (show n+1≤j by omega) (by omega) (fun p=>p.1.2 (.inl rfl)) (by
          intro z b t;by_cases e : z=j
          · subst z;simp [CrestPass.hole,p,duo,cut,D]
          unfold CrestPass.hole;rw [and_iff_left e]
          exact not_congr ⟨fun q=>⟨⟨q,by unfold D;omega⟩,by unfold D;omega⟩,fun q=>q.1.1⟩)
      omega
    rw [popEq (Q:=CrestPass.hole a P) (by intro z b t;unfold CrestPass.hole;exact not_congr ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
    omega
  · rw [popEq (Q:=P) (by intro z b t;exact ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
    exact b.en
  exact iff_of_false (fun q=>q.2 (.inl rfl)) (fun p=>t.elim (fun e=>p.1.2 (.inl e)) (fun h=>h p.1.1))

#print axioms Box.fire
#print axioms Box.upper
#print axioms Box.high
end
end Screen.Coast.GapPass
