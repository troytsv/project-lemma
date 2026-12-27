import ArchSpanEchoLast
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

def surge (a k : Nat) (P : Pos) :=
  ∀ z, lo a k+2*a+2*k+1≤z → z<lo a k+3*a+k → P z

theorem finalPair (s : Data a c k n) (g : Complete a c k P) (f : surge a k P)
    (l : lo a k+2*a+2*k+1≤x) (r : x<lo a k+3*a+k) : Answer a c P (lo a k+a+k) x := by
  have :=s.ranges
  let y:=lo a k+a+k
  have h:y=lo a k+a+k:=rfl
  have v:y<endZ a k:=by unfold endZ;omega
  refine ⟨g.haveAt _ (by omega) v,⟨f _ l r,by unfold D;omega⟩,?_⟩
  apply Echo.loss s g
  refine ⟨⟨(g.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),?_⟩,?_,?_,?_⟩
  · intro j t d
    exact (below2 d (by omega)).mpr (g.haveAt _ t (by omega))
  · intro j d;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega
  · intro j d p;have :=p.1.2;unfold D at *;omega
  have w:pop (duo a c P y x) (lo a k+2*a+2*k+1) (lo a k+3*a+k)+1 =
      pop P (lo a k+2*a+2*k+1) (lo a k+3*a+k):=by
    apply popDrop l r (f _ l r)
    intro j t d;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega
  rw [popfull f] at w
  unfold y at w;omega

theorem frozen (s : Data a c k n) (f : Frozen a c (Physical.Board a c) (8*a-c) (Rim.first a c) P) :
    Complete a c k P ∧ surge a k P := by
  have :=s.ranges
  have z:endZ a k=8*a-c:=by unfold endZ;omega
  refine ⟨?_,?_⟩
  · unfold Complete;rw [z]
    exact frontRoom s.toSize.region (by omega) f.1
  intro x u v
  apply f.2
  · have b:=fullAfter s.toSize.region (b:=2*a) (by omega) (x-2*a)
    rwa [show 2*a+(x-2*a)=x by omega] at b
  rintro ⟨i,p,t⟩;unfold Rim.first hole at p;omega

theorem lower (s : Data a c k n) :
    Local a c off (Physical.Board a c) (8*a-c) (Rim.first a c) off := by
  have :=s.ranges
  refine ⟨?_,?_⟩
  · intro Q q
    obtain ⟨g,f⟩:=frozen s q
    refine iff_of_false ?_ id
    rintro (h|⟨x,l,v⟩)
    · exact h
    by_cases e:x=lo a k+a+k
    · subst x
      exact (finalPair s g f (Nat.le_refl _) (by omega)).reject v
    exact excluding s g (by unfold endZ;omega) e v
  intro Q q i d _
  obtain ⟨g,f⟩:=frozen s q
  unfold Rim.first hole at d
  have m:=finalPair s g f (x:=8*a-c+i) (by omega) (by omega)
  exact .inr ⟨_,by omega,(m.flip (by unfold D;omega)).2⟩

theorem proved (s : Rim.Size a c) :
    Local a c off (Physical.Board a c) (8*a-c) (Rim.first a c) off := by
  obtain ⟨b,e,o,g⟩:=s
  exact lower (k:=a-c) (n:=c-1) ⟨⟨by omega,by omega,by omega,by omega,by omega⟩,by omega,by omega⟩
#print axioms lower
#print axioms proved
end Span
end
end Current.Wide.Arch

