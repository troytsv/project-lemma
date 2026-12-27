import GapPassFilmWordEnd
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open ZeroRead


theorem four (s : Bounds a c k n) (f : Room a c (3*a) P) (l : 3≤i) (ij:i<j) (u : j≤n)
    (q : ∀ t,t≤a → (P (3*a+t) ↔ t≠1 ∧ t≠2 ∧ t≠i ∧ t≠j))
    (top : ∀ y,P y → 4*a<y → 4*a+k+j<y ∧ y<5*a)
    (ev : pop P (4*a+k+1) (5*a)%2=0) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction w : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind t ih =>
    have p0 := (q 0 (by omega)).mpr (by omega)
    rw [Nat.add_zero] at p0
    have q1 : ¬P (3*a+1) := fun p=>(q _ (by omega) |>.mp p).1 rfl
    have pa : P (4*a) := by rw [show 4*a=3*a+a by omega,q _ (by omega)];omega
    have ph := (q (k+n) (by omega)).mpr (by omega)
    have same : P (4*a) ↔ P (3*a+(k+n)) := iff_of_true pa ph
    have h : pop (CrestPass.hole a P) 1 (a+1)%2=0 := by
      rw [Rim.popAdd _ (j:=2) (by omega) (by omega),
        popSingle (x:=1) (by omega) (by omega) q1 (by intros;omega),
        countThree (i:=2) (j:=i) (x:=j) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by intro z l u;unfold CrestPass.hole;rw [q _ (by omega)];omega)]
    have g : ZeroRead.Layer a c k n P := ⟨f,p0,fun x l v=>(q _ (by omega)).mpr (by omega),
      fun y p d=>by have := top y p d;omega,h,ev⟩
    by_cases ym : P (4*a+(k+n))
    case neg => exact pairedCore s g q1 same ym
    obtain ⟨y,d,b,v,ne⟩:=popOther (by omega) (by omega) ym ev
    have :=top y v (by omega)
    have narrow : j≤n-2 := by omega
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,r⟩
    by_cases lo : x≤3*a
    · exact g.floor s q1 same lo ⟨p,r⟩
    by_cases hi : 4*a<x
    · obtain ⟨z,pz,m,low⟩:=g.above s hi p
      have dec := size_down (Q:=duo a c P x z) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) (g.cap x p hi).2
      exact (Interval.recursion.mp r).2 ⟨z,pz,ih _ (w ▸ dec) (P:=duo a c P x z) m.f
        (fun i t=>(low _ (by omega)).trans (q i t)) (fun y p=>top y p.1.1) m.ev rfl⟩
    by_cases mid : x<4*a-1
    · exact g.table s (by omega) (by omega) (.inr ⟨mid,same⟩) ⟨p,r⟩
    by_cases last : x=4*a
    · subst x
      have hv :=Narrow.toggle (a:=a) (by omega) (by omega) p c
      refine strike (P:=cut a c P (4*a)) s ⟨f.toReady.keep s.toSize (by omega),
        fun z e w=>⟨f.haveAt _ e w,by unfold D;omega⟩⟩ ⟨g.q0,by unfold D;omega⟩
        (fun t=>q1 t.1) (fun i a b=>⟨g.mid _ a b,by unfold D;omega⟩) ?_
        (by omega) ⟨ym,by unfold D;omega⟩ ⟨j,by omega,u,fun p=>(q _ (by omega) |>.mp p.1).2.2.2 rfl⟩ r
      intro z v l
      exact g.cap z v.1 (by have :=v.2;unfold D at this;omega)
    let b:=j+j%2
    have vb : j≤b:=by unfold b;omega
    have wb : b≤j+1:=by unfold b;omega
    have eb : b%2=0:=by unfold b;omega
    have ub : b≤n-2:=by omega
    have px := (q (k+b) (by omega)).mpr (by omega)
    refine (Interval.recursion.mp r).2 ⟨_,⟨px,by unfold D;omega⟩,
      Override.word (P:=duo a c P x (3*a+(k+b))) s (holdDuo s f (by omega) (by omega))
        l ij vb wb eb ub ?_ ?_⟩
    · intro t v
      rw [duo_eq,q _ v];unfold Gone D;omega
    intro t v
    apply Nat.le_of_not_gt;intro d
    have :=top t v.1.1 d
    exact v.2 (by unfold D;omega)

#print axioms four


end
end Screen.DuoPass.Film
