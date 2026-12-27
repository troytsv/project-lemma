import CoastPassLongSight
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Bay
open Narrow Shore Screen.DuoPass
variable (s : Bounds a c k n) (h : Long a c k n P)
include s h

theorem Long.lowQ (l:1≤x) (u:x≤n) : ¬goodAt a c off P (3*a+x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  by_cases e:x%2=1
  · refine fun p=>pOdd s h.f (fun _ p=>by have :=h.cap _ p;omega) ?_ l u e p.2
    intro z l u;obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤z)
    exact h.full _ (by omega) (by omega)
  by_cases t:x<n
  · exact (Cross.firstReply s h.f (by omega:2≤x) u (h.suffix _ (by omega) t (by omega))).reject
  rw [show x=n by omega]
  by_cases b:P (5*a)
  case neg =>
    apply (Cross.firstReply s h.f (by omega:2≤n) (Nat.le_refl _) ?_).reject
    rw [pop0 (by intro z l u p;exact b (by rwa [show 5*a=z by omega]))]
  by_cases q:P (5*a+1)
  · exact ((Tide.dual s h.f h.one b q).flip (by unfold D;omega)).reject
  obtain ⟨y,a',w,p⟩:=popPoint (show pop P (5*a+1) (6*a)≠0 from
    fun v=>h.parityB.mp (by rw [v]) b)
  have vn:∀ z,5*a+n≤z → ¬P z:=fun z l p=>q (h.endB b z l p).1
  exact (h.block s b a' (Nat.lt_of_not_ge fun g=>vn y g p) p vn (fun p=>False.elim (q p))).reject

theorem Long.exchange (lx:5*a<x) (ly:5*a<y) (p:P x) (q:P y) (ne:y≠x)
    (high:P (5*a) → ∀ z,5*a+n≤z → P z → z=x ∨ z=y) :
    cut a c P x y ∧ Long a c k n (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.cap _ p;have :=h.cap _ q
  let R:=duo a c P x y
  have eq(z)(u:z≤5*a):R z ↔ P z:=⟨fun p=>p.1.1,fun p=>⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have same(z)(u:z≤5*a+1) (l:Nat) : pop R l z = pop P l z := popEq (by intro i l u;exact eq _ (by omega))
  have full (t) (l:1≤t) (u:t≤n):R (4*a+t):=(eq _ (by omega)).mpr (h.full t l u)
  have e:=popB (by omega:5*a+1≤x) (by omega:x<6*a) p (by omega) (by omega) q ne (by omega:6*a≤a+(5*a+1)) c
  refine ⟨⟨q,by unfold D;omega⟩,show Long a c k n R from
    ⟨⟨⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
      fun _ l u=>(eq _ (by omega)).mpr (h.f.haveAt _ l u)⟩,
      fun _ p=>h.cap _ p.1.1,full _ (by omega) (by omega),.inl (full _ (by omega) (by omega)),
      .inl (full _ (by omega) (by omega)),by rw [same _ (by omega)];exact h.parity⟩,
      full,(eq _ (by omega)).mpr h.three,?_,?_,?_,?_⟩⟩
  · intro t l u e;rw [same _ (by omega)];exact h.suffix _ l u e
  · intro b;obtain ⟨j,r,t,l,u,v⟩:=h.right b.1.1
    refine ⟨j,r,t,l,u,?_⟩;intro z l u;rw [eq z (by omega),v _ l u]
  · rw [eq _ (by omega),←h.parityB];change pop R (5*a+1) (6*a)+2=_ at e;omega
  intro b z l g
  rcases high b.1.1 z l g.1.1 with rfl|rfl
  · exact False.elim (g.1.2 (.inl rfl))
  exact False.elim (g.2 (.inl rfl))

#print axioms Long.lowQ
#print axioms Long.exchange
end Bay
end
end Screen.Coast
