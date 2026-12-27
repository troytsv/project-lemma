import CrestPassFourEven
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

theorem dryFirst (s : Bounds a c k m) (B : Band a c k (k+4) 5 P) :
    Answer a c P (3*a+1) (2*a+k+m) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  let R:=duo a c P (3*a+1) (2*a+k+m)
  have cap (x) (p : R x) : x<4*a := by
    apply Nat.lt_of_not_ge;intro z
    have :=B.top _ p.1.1 z
    have d:=p.1.2;unfold D at d
    have :=bandRange (i:=4) s B (by omega) (by omega) (.inr rfl) (by omega) p.1.1
    omega
  have d (j) (u : j<a) : R (2*a+j) ↔ j<k+m := by
    unfold R;rw [duo_eq,and_iff_right (B.f.haveAt _ (by omega) (by omega))]
    unfold Gone D;omega
  have q (j) (l : 1≤j) (u : j<a) : R (3*a+j) ↔ j≠1 ∧ j≠5 ∧ j≠k+4 ∧ j<k+m := by
    unfold R;rw [duo_eq,B.low _ l u];unfold Gone D;omega
  have z0 : R (3*a) := ⟨⟨B.q0,by unfold D;omega⟩,by unfold D;omega⟩
  have f:= (B.f.toReady.keep s.toSize (by omega : 2*a≤3*a+1)).keep s.toSize
    (by omega : 2*a≤2*a+k+m)
  refine ⟨B.q1,⟨B.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,?_⟩
  obtain ⟨i,ik⟩:∃ i, m+(1+2*i)=k := ⟨(k-m)/2,by omega⟩
  obtain ⟨n,bn⟩:∃ n, 3+2*n+3=m := ⟨(m-6)/2,by omega⟩
  refine (lowerBoard s.toSize (CrestWord.certify ik bn) f (fun x p=>Nat.le_of_lt (cap x p))).mp (calculate.mpr ?_)
  have t : Profile.tip a R=Profile.right := by
    simp only [Profile.tip,Profile.right,Tip.mk.injEq,onB,offB]
    exact ⟨(d 0 (by omega)).mpr (by omega),z0,fun p=>Nat.lt_irrefl _ (cap _ p)⟩
  have line : Line a k m 7 R := by
    apply rightLine s;intro j l u;rw [slotBoth,q _ (by omega) (by omega),d _ (by omega)];omega
  change CrestRead.inside (joint a k R) (Profile.tip a R) n
    (header n (joint a k R) (outside m (Profile.slot a R) i 3))=1
  rw [t,line i ik]
  refine firstTwo (w:=.head5) n 7 ?_ (by decide +kernel)
  rw [bn];refine corner s.l s.e ?_
  intro j l u
  refine glyph (by rw [q _ l (by omega)];omega) (by rw [d _ (by omega),iff_true];omega)
    (by rw [Nat.add_assoc,q _ (by omega) (by omega)];omega)
    (by rw [Nat.add_assoc,d _ (by omega)];omega)

theorem dry (s : Bounds a c k m) (B : Band a c k (k+4) 5 P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have mid : Mid a k m P:=fun _ l u=>(B.low _ (by omega) (by omega)).mpr (by omega)
  have q : ∃ j,2≤j ∧ j≤m ∧ ¬P (3*a+j):=
    ⟨5,by omega,by omega,fun p=>((B.low _ (by omega) (by omega)).mp p).1 rfl⟩
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,z⟩
  by_cases w : x≤3*a
  · exact Narrow.allLow s B.f B.q0 B.q1 (mid _ (by omega) (by omega)) _ w ⟨p,z⟩
  by_cases b : 4*a≤x
  · rcases B.top _ p b with rfl|⟨a',w⟩
    · exact stepOff s (evenTop s) B.toRail B.hsOdd mid q ⟨p,z⟩
    have :=bandRange (i:=4) s B (by omega) (by omega) (.inr rfl) a' p;omega
  obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  by_cases a' : x=1
  · subst x;exact (dryFirst s B).reject ⟨p,z⟩
  have e : ys a k (cut a c P (3*a+x))=0 := by
    apply pop0;intro y l u p
    have :=bandRange (i:=4) s B (by omega) (by omega) (.inr rfl) (by omega) p.1;omega
  exact (aimAny s (evenTop s) B.toRail B.hsOdd mid q (by omega) (by omega) p (by rw [e])).reject ⟨p,z⟩

#print axioms dry

end Quad
end
end Screen.DuoPass.FifthHigh

