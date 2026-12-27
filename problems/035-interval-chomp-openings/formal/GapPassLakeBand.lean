import GapPassLakeFall
import GapPassLakePlay
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open Current Current.Wide.Crest Current.Wide.Arch.CrestWord
namespace Bay
open Lake
variable {h : Nat} {f : Nat → Joint} {w z₀ : Tag}


open Dawn
theorem respond (s : Bounds a c k m) (B : Band a c k (k+i) 4 P)
    (l : 6≤i) (u : i≤m) (e : i%2=0) (v : ys a k P%2=1)
    (g : 4*a+k<x) (p : P x) : Answer a c P (3*a+1) x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have q : ¬P (3*a+4):=fun p=>((B.low _ (by omega) (by omega)).mp p).1 rfl
  let R:=duo a c P (3*a+1) x
  have f:Room a c (3*a) R:=kept s.toSize B.f (by omega) (by omega)
  have cap (j) (y : P j) (z : 4*a+k<j) : 4*a+k+5≤j ∧ j<4*a+k+i := by
    have :=B.top _ y (by omega)
    have t:¬D a c (3*a+4) j:=fun d=>q (B.f.toReady.down s.toSize (by omega) y d)
    have b:¬D a c (3*a+(k+i)) j:=fun d=>((B.low _ (by omega) (by omega)).mp
      (B.f.toReady.down s.toSize (by omega) y d)).2 rfl
    unfold D at t b;omega
  have :=cap _ p g
  have hi (j) (l : 1≤j) (u : j≤m) : R (3*a+k+j) ↔ j≠i := by
    unfold R;rw [duo_eq,Nat.add_assoc (3*a) k,B.low _ (by omega) (by omega)]
    unfold Gone D;omega
  refine ⟨B.q1,⟨p,by unfold D;omega⟩,
    Pattern.loss s (h:=i) (r:=m) (P:=R)
      ⟨f.toReady,Nat.le_refl _,⟨l,u,e,s.e,fun p=>(hi _ (by omega) u).mp p rfl,?_,?_⟩,
       ?_,?_,by intros;omega,?_,?_⟩⟩
  · intro j a b;exact (hi _ a (by omega)).mpr (by omega)
  · intro j l u d;rw [hi _ (by omega) u,hi _ (by omega) (by omega)];omega
  · intro j a b;exact iff_of_true (f.haveAt _ a b) (by omega)
  · intro j a
    by_cases j' : j=0
    · subst j;exact iff_of_true ⟨⟨B.q0,by unfold D;omega⟩,by unfold D;omega⟩ (by omega)
    unfold R;rw [duo_eq,B.low _ (by omega) (by omega)];unfold Gone D;omega
  · intro j y z;exact cap j y.1.1 (by have :=B.top _ y.1.1 z;have :=y.1.2;unfold D at this;omega)
  have t:=popDrop (Q:=R) (by omega : 4*a+k+1≤x) (by omega: x<5*a) p (by
    intro z l r;unfold R;rw [duo_eq];apply and_congr_right;intro h
    have := cap _ h (by omega)
    unfold Gone D;omega)
  unfold ys at v ⊢;omega

theorem large (s : Bounds a c k m) (B : Band a c k (k+i) 4 P)
    (l : 6≤i) (u : i≤m-2) (e : i%2=0) (v : ys a k P%2=1) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have q : ¬P (3*a+4):=fun p=>((B.low _ (by omega) (by omega)).mp p).1 rfl
  have cap (j) (y : P j) (z : 4*a+k<j) (b : j<5*a) : 4*a+k+5≤j ∧ j<4*a+k+i := by
    have t:¬D a c (3*a+4) j:=fun d=>q (B.f.toReady.down s.toSize (by omega) y d)
    have b:¬D a c (3*a+(k+i)) j:=fun d=>((B.low _ (by omega) (by omega)).mp
      (B.f.toReady.down s.toSize (by omega) y d)).2 rfl
    unfold D at t b;omega
  have d:=v;unfold ys at d
  obtain ⟨y,g,t,py⟩:=popPoint (P:=P) (l:=4*a+k+1) (r:=5*a) (by omega)
  have :=cap _ py (by omega) t
  have l' : 6≤i := by omega
  have mid:=B.toRail.mid s v
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,z⟩
  by_cases w : x≤3*a
  · exact Narrow.allLow s B.f B.q0 B.q1 (mid _ (by omega) (by omega)) _ w ⟨p,z⟩
  by_cases b : 4*a≤x
  · rcases B.top _ p b with rfl|⟨a',w⟩
    · exact stepOff s (evenTop s) B.toRail B.hsOdd mid ⟨4,by omega,by omega,q⟩ ⟨p,z⟩
    exact ((Bay.respond s B l' (by omega) e v a' p).flip (by unfold D;omega)).reject ⟨p,z⟩
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  by_cases a' : j=1
  · subst j;exact (Bay.respond s B l' (by omega) e v (by omega) py).reject ⟨p,z⟩
  by_cases f : ys a k (cut a c P (3*a+j))%2=0
  · exact (aimAny s (evenTop s) B.toRail B.hsOdd mid ⟨4,by omega,by omega,q⟩
      (by omega) (by omega) p f).reject ⟨p,z⟩
  let R:=cut a c P (3*a+j)
  have rail:=B.toRail.trim s (by omega : 3*a+2≤3*a+j) (by omega) (.inl (by omega))
  have par : hs a R%2=0 := by unfold R;rw [dual s p (by omega) (by omega)];have :=B.hsOdd;omega
  have odd : ys a k R%2=1:=by unfold R;omega
  by_cases n : R (3*a+(k+m))
  · have eq : ys a k (cut a c R (3*a+(k+m)))=ys a k R := by
      apply popEq;intro x t u;apply and_iff_left_of_imp;intro p
      have :=cap _ p.1 (by omega) u;unfold D;omega
    exact (Interval.recursion.mp z).2 ⟨_,n,fall4 s (evenTop s) (closeBoth s).1
      (rail.trim s (by omega) (by omega) (.inl (by omega)))
      (by rw [dual s n (by omega) (by omega)];omega) (by rwa [eq])
      (fun p=>q p.1.1) (fun p=>p.2 (.inl rfl))⟩
  by_cases d : R (3*a+2)
  · have eq : ys a k (cut a c R (3*a+2))=ys a k R := by
      apply popEq;intro x t u;apply and_iff_left_of_imp;intro p
      have :=cap _ p.1 (by omega) u;unfold D;omega
    exact (Interval.recursion.mp z).2 ⟨_,d,Odd.loss s (evenTop s) (closeBoth s).1
      ⟨rail.trim s (by omega) (by omega) (.inl (by omega)),fun p=>p.2 (.inl rfl),
        by rw [dual s d (by omega) (by omega)];omega,by rwa [eq]⟩ (fun p=>n p.1)⟩
  exact d ⟨(B.low 2 (by omega) (by omega)).mpr (by omega),
    by have v:=show j=k+m from Classical.byContradiction (fun g=>
        n ⟨(B.low _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩)
       unfold D;omega⟩
#print axioms large
end Bay
end
end Screen.DuoPass.FifthHigh
