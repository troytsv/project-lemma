import CrestPassFourReturn
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Current Current.Wide.Crest Current.Wide.Arch.CrestWord
set_option maxRecDepth 5000
namespace Quad
open Lake (Context blank takeOne takeTwo stepAt Glyph Ripple Line rightLine sideLine darkLine glyph)
variable {h n t j : Nat}


open Dawn

theorem even (s : Bounds a c k m) (B : Band a c k (k+i) j P)
    (l : 4≤i) (u : i<m) (e : i%2=0) (r : j=4 ∨ j=5) (v : ys a k P%2=1) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have q : ¬P (3*a+j):=fun p=>((B.low _ (by omega) (by omega)).mp p).1 rfl
  have cap:=fun x p z=>bandRange (x:=x) s B l (by omega) r z p
  have d:=v;unfold ys at d
  obtain ⟨y,g,t,py⟩:=popPoint (P:=P) (l:=4*a+k+1) (r:=5*a) (by omega)
  have mid:=B.toRail.mid s v
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,z⟩
  by_cases w : x≤3*a
  · exact Narrow.allLow s B.f B.q0 B.q1 (mid _ (by omega) (by omega)) _ w ⟨p,z⟩
  by_cases b : 4*a≤x
  · rcases B.top _ p b with rfl|⟨a',w⟩
    · exact stepOff s (evenTop s) B.toRail B.hsOdd mid ⟨j,by omega,by omega,q⟩ ⟨p,z⟩
    exact ((returnY s B l (by omega) e r v a' p).flip (by unfold D;omega)).reject ⟨p,z⟩
  obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  by_cases a' : x=1
  · subst x;exact (returnY s B l (by omega) e r v (by omega) py).reject ⟨p,z⟩
  by_cases f : ys a k (cut a c P (3*a+x))%2=0
  · exact (aimAny s (evenTop s) B.toRail B.hsOdd mid ⟨j,by omega,by omega,q⟩
      (by omega) (by omega) p f).reject ⟨p,z⟩
  let R:=cut a c P (3*a+x)
  have rail:=B.toRail.trim s (by omega : 3*a+2≤3*a+x) (by omega) (.inl (by omega))
  have par : hs a R%2=0 := by unfold R;rw [dual s p (by omega) (by omega)];have :=B.hsOdd;omega
  have odd : ys a k R%2=1:=by unfold R;omega
  have stay (t) (tl : 2≤t) (tu : t<a) (nt : t≠x) (t2 : t=2 ∨ t=3 ∨ t=k+m) :
      R (3*a+t) ∧ ys a k (cut a c R (3*a+t))%2=1 := by
    refine ⟨⟨(B.low _ (by omega) tu).mpr (by omega),by unfold D;omega⟩,?_⟩
    rw [show ys a k (cut a c R (3*a+t)) = ys a k R by
      apply popEq;intro x l u;apply and_iff_left_of_imp;intro p
      have :=cap _ p.1 (by omega);unfold D;omega]
    exact odd
  by_cases small : x=2 ∨ x=3
  · obtain ⟨t,v⟩:=stay (k+m) (by omega) (by omega) (by omega) (.inr (.inr rfl))
    have last:=rail.trim s (by omega : 3*a+2≤3*a+(k+m)) (by omega) (.inl (by omega))
    have d : hs a (cut a c R (3*a+(k+m)))%2=1 := by rw [dual s t (by omega) (by omega)];omega
    refine (Interval.recursion.mp z).2 ⟨_,t,?_⟩
    rcases small with rfl|rfl
    · exact Odd.loss s (evenTop s) (closeBoth s).1 ⟨last,fun p=>p.1.2 (.inl rfl),d,v⟩
        (fun p=>p.2 (.inl rfl))
    exact fall s (evenTop s) (closeBoth s).1 (closeBoth s).2 last d v
      (fun p=>p.1.2 (.inl rfl)) (fun p=>p.2 (.inl rfl))
  obtain ⟨t,v⟩:=stay 2 (by omega) (by omega) (by omega) (.inl rfl)
  have b : Odd a c k (cut a c R (3*a+2)) :=
    ⟨rail.trim s (by omega) (by omega) (.inl (by omega)),fun p=>p.2 (.inl rfl),
      by rw [dual s t (by omega) (by omega)];omega,v⟩
  refine (Interval.recursion.mp z).2 ⟨_,t,?_⟩
  by_cases endQ : x=k+m
  · subst x;exact b.loss s (evenTop s) (closeBoth s).1 (fun p=>p.1.2 (.inl rfl))
  refine Wing.oddReach s (evenTop s) b ⟨⟨(stay 3 (by omega) (by omega) (by omega)
    (.inr (.inl rfl))).1,by unfold D;omega⟩,
    ⟨(stay (k+m) (by omega) (by omega) (by omega) (.inr (.inr rfl))).1,by unfold D;omega⟩,?_⟩
  intro z p l;have :=cap _ p.1.1 l;omega

#print axioms even

end Quad
end
end Screen.DuoPass.FifthHigh

