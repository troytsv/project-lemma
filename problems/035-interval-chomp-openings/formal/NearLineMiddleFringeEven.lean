import NearLineMiddleFringeSpec
import NearLineMiddleProtectedClose
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


structure EvenStop (a c r l : Nat) (P : Board) : Prop extends Frame a c P where
  lo : 2≤r
  even : r%2=0
  lt : r<l
  odd : l%2=1
  hi : l≤c-5
  row : ∀ z,a≤z → z<2*a → (P z ↔ z≠a+k a c)
  col : ∀ z,2*a≤z → (P z ↔ z<2*a+k a c ∧ z≠2*a+r ∧ z≠2*a+l)

theorem EvenStop.eb (s : Size a c) (u : EvenStop a c r l P) : above a P%2=0 := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd;have :=u.lt;have :=u.even
  have h : above a P+1=2*a-a := Spine.missingCount (i:=a+k a c) (by omega) (by omega) u.row
  omega

theorem EvenStop.ct (s : Size a c) (u : EvenStop a c r l P)
    (d : l<t) (v : t≤k a c) : T a P t+2=t := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd;have :=u.lt;have :=u.even
  have h : pop P (2*a) (2*a+t)+1=pop (fun z=>z≠2*a+r) (2*a) (2*a+t) :=
    popDrop (x:=2*a+l) (by omega) (by omega) (by omega)
      (by intro z b d;rw [u.col _ b];omega)
  have m : pop (fun z=>z≠2*a+r) (2*a) (2*a+t)+1=2*a+t-2*a :=
    Spine.missingCount (i:=2*a+r) (by omega) (by omega) (fun _ _ _=>Iff.rfl)
  unfold T;omega

theorem EvenStop.high (s : Size a c) (u : EvenStop a c r l P)
    (d : a+(c-2)≤x) (v : x<2*a) (p : P x) : won a c (cut a c P x) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd;have :=u.lt;have :=u.even
  let Q:=duo a c P x (a+l)
  have q:=(u.row (a+l) (by omega) (by omega)).mpr (by omega)
  have col (z) (b : 2*a≤z) : Q z ↔ z<2*a+l ∧ z≠2*a+r := by
    unfold Q;rw [duoEq,u.col _ b];unfold D;omega
  have row (z) (b : a≤z) (e : z<2*a) : Q z ↔ z≠a+k a c ∧ z≠x ∧ z≠a+l := by
    unfold Q;rw [duoBefore (by omega) (by omega),u.row _ b e]
  have h : above a Q+2=above a P:=duoCount p q (by omega) (by omega) v (by omega)
    (by omega) (by omega) c
  have :=u.eb s
  apply done (survives q (by omega) (by omega))
  apply extendedE s (lowLaw s) (Table.highRule s) (common s).hall (P:=Q) (r:=r)
  · exact duoFrame u.toFrame (by omega) (by omega)
  · intro z p;by_cases h:2*a≤z
    · have :=(col _ h).mp p;omega
    omega
  · omega
  · omega
  · omega
  · exact fun _ _=>(col _ (by omega)).mpr (by omega)
  · rw [col _ (by omega)];omega
  · have m : pop Q (2*a) (2*a+l)+1=2*a+l-2*a :=
      Spine.missingCount (i:=2*a+r) (by omega) (by omega) (by intro i b v;rw [col _ b];omega)
    unfold T
    rw [NearRim.popAdd _ (j:=2*a+l) (by omega) (by omega),pop0 (l:=2*a+l)
      (by intro i b v;rw [col _ (by omega)];omega)]
    omega
  · omega
  · intro _
    by_cases w:a+k a c+l=x
    · exact ⟨l+1,by omega,(row _ (by omega) (by omega)).mpr (by omega),
        fun _ p=>by have :=(col _ (by omega)).mp p;omega⟩
    exact ⟨l,by omega,(row _ (by omega) (by omega)).mpr (by omega),
      fun _ p=>by have :=(col _ (by omega)).mp p;omega⟩
  refine ⟨fun i=>i-1,?_⟩
  intro i d b p o
  dsimp only
  exact ⟨by omega,by omega,by omega,(row (a+(i-1)) (by omega) (by omega)).mpr (by omega),by intros;omega⟩

#print axioms EvenStop.high

end
end NearPass.Index
