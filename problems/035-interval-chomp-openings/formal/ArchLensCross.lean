import ArchLensSides
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Lens
open Profile CapeRead Relay Cape Mast
set_option maxHeartbeats 1800000
open Upper
theorem Tray.left (s : Size a c k n) (o : n%2=1) (f : Tray a c k n j P) :
    Answer a c P (2*a) (a+2) := by
  have :=f.lo;have :=f.hi;have :=s.offset;have :=s.sum;have :=s.odd;have :=s.big;have :=s.wide
  let Q:=cut a c P (2*a)
  have y : Q (2*a+1) := ⟨(f.row _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩
  have z : ¬Q (3*a) := fun p=>p.2 (by unfold D;omega)
  have v:=popfull (P:=Q) (l:=2*a+k+(2+1)) (r:=3*a) (by
    intro i l h;exact ⟨(f.row _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩)
  refine ⟨(f.row _ (by omega) (by omega)).mpr (by omega),generator s (f.toReady.keep s (Nat.le_refl _)) (d:=true) ?_
    (top s o ⟨(f.row _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩) ?_ (by rw [bit0 z];decide)⟩
  · intro i l _ p e
    have w : i=2*a+1 := by
      have m:i≠2*a :=fun v=>p.2 (.inl v.symm)
      by_cases g : 2*a+1<i
      · exact False.elim (e _ (by omega) g y)
      omega
    simp;omega
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · rw [v];simp;omega
  · rw [Nat.add_zero,popSingle (by omega : 2*a≤2*a+1) (by omega : 2*a+1<2*a+2) y
      (by intro i l h p;have m:i≠2*a:=fun v=>p.2 (.inl v.symm);omega)]
    rfl
  rw [pop0 (by intro i l h p;exact p.2 (by unfold D;omega))]
  rfl

theorem Tray.mark (s : Size a c k n) (o : n%2=1) (h : Tray a c k n j P)
    (t : j+2<n) (l : 3*a<x) (r : x<3*a+j) :
    Answer a c P x (a+(j+2)) := by
  have :=s.offset;have :=s.sum;have :=s.odd;have :=s.big;have :=s.wide;have :=h.lo;have :=h.even
  let Q:=cut a c P x
  have u (y) (l : 2*a≤y) (r : y<3*a) : Q y ↔ y≠2*a+j := by
    unfold Q cut D;rw [h.row _ l r];omega
  have p : Q (2*a):=(u _ (by omega) (by omega)).mpr (by omega)
  have z : Q (3*a):=⟨(h.first _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩
  refine ⟨(h.first _ (by omega) (by omega)).mpr (by omega),
    generator s (h.toReady.keep s (by omega)) (d:=false) ?_
      (top s o ((u _ (by omega) (by omega)).mpr (by omega))) ?_ (by rw [bit1 z];decide)⟩
  · intro y g _ _ b
    have w:y=2*a:=Nat.le_antisymm (Nat.le_of_not_gt fun e=>b _ (Nat.le_refl _) e p) g
    simp;omega
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · change pop Q (2*a+k+(j+2+1)) (3*a)%2=1
    rw [popfull (by intro y g r;exact (u y (by omega) r).mpr (by omega))];omega
  · have w:=popDrop (Q:=Q) (P:=fun _=>True) (by omega : 2*a≤2*a+j) (by omega : 2*a+j<2*a+(j+2))
      trivial (by intro y l r;rw [u _ l (by omega),true_and])
    rw [popfull (fun _ _ _=>trivial)] at w
    change pop Q (2*a) (2*a+(j+2))%2=1
    omega
  change pop Q (3*a+1) (3*a+(j+2))%2=0
  rw [popRestrict (t:=3*a+j) (P:=fun y=>y≠x) (by omega) (by
    intro y g w;unfold Q cut D;rw [h.first _ (by omega) (by omega)];omega)]
  have b:=popDrop (Q:=fun y=>y≠x) (P:=fun _=>True) (by omega : 3*a+1≤x)
    r trivial (by intro y _ _;rw [true_and])
  rw [popfull (fun _ _ _=>trivial)] at b
  omega

theorem Tray.midMove (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1)
    (f : Foundation a c k n) (h : Tray a c k n j P)
    (p : P (2*a+i)) (g : 1≤i) (b : i≤k+1) :
    Play a c off true (cut a c P (2*a+i)) := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=h.lo;have :=h.hi;have :=h.even
  by_cases u : i<j ∧ i%2=1
  · have q:=oddReturn s o h.toReady g u.1 u.2 h.even h.hi
      (fun _ l r=>(h.row _ l (by omega)).mpr (by omega))
      (fun _ l r=>(h.row _ (by omega) r).mpr (by omega))
      (fun _ l r=>(h.first _ l (by omega)).mpr r)
    exact .pick q.2.1 q.2.2
  have q:=eraseMiddle s o w f h.toReady h.lo h.hi h.bound h.row
    (fun _ l r=>h.first _ l (by omega)) p (by omega) b (r:=if i=k then k+1 else k)
    (by split <;>omega) (by split <;>omega) (by split <;>omega) (by omega)
  exact .pick q.2.1 q.2.2

theorem Tray.gens (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1) (f : Foundation a c k n)
    (v : Portable a c k n) (h : Tray a c k n j P) (l : x<2*a) (p : P x) :
    Play a c off true (cut a c P x) := by
  have :=s.offset;have :=s.sum;have :=s.wide;have :=s.big
  obtain ⟨g,i⟩:=h.ok.1 x p
  rw [←Physical.monoid s.region.2.1,Interval.member s.region] at i
  let Q:Pos:=fun y=>P y ∧ y≤3*a+k
  have u : cut a c P x=cut a c Q x := by
    funext y;apply propext;constructor
    · intro q
      have b:=q.2;unfold D at b
      exact ⟨⟨q.1,by omega⟩,q.2⟩
    exact fun q=>⟨q.1.1,q.2⟩
  rw [u]
  have :=h.hi
  have z:Lift a c k n j Q:=by
    refine ⟨⟨⟨fun y d=>h.ok.1 y d.1,?_⟩,fun y d e=>⟨h.gen _ d e,by omega⟩⟩,h.lo,h.hi,h.even,
      fun _ d=>h.bound _ d.1,?_,?_,?_,?_⟩
    · intro y d t b l q;exact ⟨h.ok.2 y d.1 t b l q,Nat.le_trans l d.2⟩
    · intro y d e;unfold Q;rw [and_iff_left (by omega),h.row _ d e]
    · intro y d e;unfold Q;rw [h.first _ d e];omega
    · rw [pop0 (by intro y b _ t;have :=t.2;omega)]
    rw [pop0 (by intro y b _ t;have :=t.2;omega)]
  cases z.loss s o w f v with
  | all _ b => exact b _ ⟨p,by omega⟩
#print axioms Tray.midMove
#print axioms Tray.mark
#print axioms Tray.gens
end Lens
end
end Current.Wide.Arch

