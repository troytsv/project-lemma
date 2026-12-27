import ArchGateFloor
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Gate
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
variable {d L e z p : Nat}
theorem Rail.tap (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1)
    (h : Rail a c k n d L P) (l : 1≤i) (r : i≤L) (g : d=k → i≠k-1) :
    ∃ j, n<j ∧ j≤k+1 ∧ Answer a c P (4*a+i) (2*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.odd;have :=h.width
  let j:=if d=k-2 ∧ i=k-3 then k else max (n+1) (i+2-i%2)
  have t:n<j ∧ j≤k+1 ∧ j-n≤i ∧ i<j ∧ (if j≤d then j else j-1)%2=0 := by
    unfold j;rw [Nat.max_def];repeat' split
    all_goals omega
  have p:P (4*a+i):=(h.layer _ (by omega) (by omega)).mpr (by omega)
  let Q:=cut a c P (4*a+i)
  have m:Room a c (3*a+n) Q:=⟨h.toReady.keep s (by omega),
    fun i l r=>⟨h.haveAt i l r,by unfold D;omega⟩⟩
  have q:pop P (3*a) (3*a+j)%2=0:=by rw [h.qcount t.2.1];exact t.2.2.2.2
  refine ⟨j,t.1,t.2.1,p,(Lens.far s o (by omega) m (Nat.le_refl _) (by omega : n≤j)
    t.2.1).mpr ⟨?_,?_⟩⟩
  · rw [popEq (P:=Q) (Q:=P) (l:=3*a) (r:=3*a+j) (fun _ _ _=>and_iff_left (by unfold D;omega)),q]
  have y:=h.slots s o w (by omega) t.2.1 q
  have z:=popDrop (Q:=Q) (by omega : 4*a+(j-n)≤4*a+i) (by omega : 4*a+i<4*a+j) p (by
    intro z b t;unfold Q cut D;apply and_congr_right;intro;omega)
  omega

theorem initial (s : Size a c k n) (o : n%2=1) (f : Foundation a c k n)
    (h : Room a c b P) (u : 3*a+k≤b) (l : 2≤j) (r : j≤k-n) :
    Answer a c P (3*a+j) (2*a+k) := by
  have :=s.offset;have :=s.sum;have :=s.big;have :=s.odd;have :=s.wide
  let Q:=duo a c P (3*a+j) (2*a+k)
  have p (y) (d : 2*a≤y) (e : y<3*a) : Q y ↔ y≠2*a+k := by
    unfold Q duo cut D
    rw [and_iff_right (h.haveAt _ d (by omega))];omega
  refine h.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega) (f Q ?_)
  refine ⟨(h.toReady.keep s (by omega)).keep s (by omega),(fun y q=>?_),
    (p _ (by omega) (by omega)).mpr (by omega),
    iff_of_true ((p _ (by omega) (by omega)).mpr (by omega)) ((p _ (by omega) (by omega)).mpr (by omega)),
    fun i _ _=>(p _ (by omega) (by omega)).mpr (by omega),
    fun _=>⟨⟨h.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,?_,?_⟩
  · have z:=q.2;have v:=q.1.2;unfold D at z v;omega
  · have v:=popDrop (P:=fun _=>True) (Q:=Q) (by omega : 2*a≤2*a+k)
      (by omega : 2*a+k<3*a) trivial (by intro z i e;rw [p z i e,true_and])
    rw [popfull (fun _ _ _=>trivial)] at v;omega
  have eq (y) (d : 3*a≤y) (e : y<4*a) : Q y ↔ y≠3*a+j ∧ y<3*a+k := by
    unfold Q duo cut D
    by_cases z:y<3*a+k
    · rw [and_iff_right (h.haveAt _ (by omega) (by omega))];omega
    exact iff_of_false (fun t=>t.2 (by omega)) (by omega)
  rw [popRestrict (t:=3*a+k) (P:=fun y=>y≠3*a+j) (by omega) eq]
  have w:=popDrop (P:=fun _=>True) (Q:=fun y=>y≠3*a+j) (by omega : 3*a≤3*a+j)
    (by omega : 3*a+j<3*a+k) trivial (by intro z i e;rw [true_and])
  rw [popfull (fun _ _ _=>trivial)] at w;omega

theorem Rail.head (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1)
    (h : Rail a c k n (k+1) k P) (l : 2≤j) (r : j<n) :
    Answer a c P (3*a+j) (2*a+k) := by
  have :=s.sum;have :=s.offset;have :=s.big
  apply initial s o (foundation s o) (b:=3*a+k) _ (Nat.le_refl _) l (by omega)
  refine ⟨h.toReady,?_⟩
  intro y d g
  by_cases e:y<3*a
  · exact h.haveAt _ d (by omega)
  exact (h.line _ (by omega) (by omega)).mpr (by omega)
#print axioms Rail.head
#print axioms Rail.tap
end Gate
end
end Current.Wide.Arch

