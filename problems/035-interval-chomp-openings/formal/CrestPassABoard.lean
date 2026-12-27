import CrestPassAStart
namespace Current.Wide.Arch.CrestPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

namespace Incline

def total (a k n : Nat) (P : Pos) :=
  pop (hole a P) 2 (n-1) + pop (hole a P) (n+2) (k+n)

theorem pieces (a k m : Nat) (P : Pos) (w : 3+2*m+5≤k) :
    let n := 3+2*m+3
    total a k n P =
      pop (hole a P) (n+2) (k+1) + space (joint a k P (3+2*m+2)).h +
      gap (joint a k P (3+2*m+1)) + remains a k P (3+2*m) := by
  simp only [total]
  rw [Rim.popAdd _ (l:=3+2*m+3+2) (j:=k+1) (by omega) (by omega)]
  have g := follows a k P (show 1≤3+2*m by omega)
  unfold remains at g ⊢
  rw [show 3+2*m+3-1=3+2*m+1+1 by omega,
    show k+(3+2*m+3)=k+(3+2*m+1)+1+1 by omega,
    grow _ (l:=k+1) (by omega)]
  simp only [joint,Nat.add_assoc (3*a) k,spaceInk]
  simp only [joint,Nat.add_assoc (3*a) k] at g
  rw [show k+(3+2*m+1)+1=k+(3+2*m+2) by omega] at g ⊢
  omega

theorem read (sz : Size a c k n) (ev : n%2=0) (w : n+5≤k)
    (f : Room a c (3*a) P) (q0 : P (3*a))
    (cap : ∀ y, P y → y<4*a) (missing : hole a P (n+1))
    (link : P (3*a+n) ↔ P (3*a+(n-1)))
    (upper : total a k n P ≤ 2)
    (go : ∀ m s, 3+2*m+3=n → (s,pop (hole a P) (n+2) (k+1)) ∈ bound →
      (∀ j, 1≤j → j≤n → joint a k P j ∈ glyphs) →
      (joint a k P n).q=(joint a k P (n-1)).q →
      inside (joint a k P) right m (header m (joint a k P) s)=1) :
    Loss a c off P := by
  have :=sz.sum; have :=sz.offset; have :=sz.big; have :=sz.odd
  obtain ⟨r,eq⟩ : ∃ r, n+(1+2*r)=k := ⟨(k-n)/2,by omega⟩
  obtain ⟨m,e⟩ : ∃ m, 3+2*m+3=n := ⟨(n-6)/2,by omega⟩
  have g : ∀ j, 1≤j → j≤n → joint a k P j ∈ glyphs := by
    intro j l u
    unfold joint
    rw [onB.mpr (f.haveAt (2*a+j) (by omega) (by omega)),
      onB.mpr (f.haveAt (2*a+k+j) (by omega) (by omega))]
    cases ink P (3*a+j) <;> cases ink P (3*a+k+j) <;> decide
  have z : (outside n (slot a P) r 3,pop (hole a P) (n+2) (k+1)) ∈ bound := by
    have few : pop (hole a P) (n+2) (k+1) ≤ 2 := by
      have g:=monoPop (hole a P) (l:=n+2) (by omega : k+1≤k+n)
      unfold total at upper;omega
    rw [←eq] at few
    rw [←eq,←Nat.zero_add (pop _ _ _)]
    refine descend r (.head _) (by omega) (by omega) ?_ ?_ (by omega)
    · exact slotLit.mpr ⟨missing,f.haveAt _ (by omega) (by omega)⟩
    intro j l u
    unfold slot
    rw [onB.mpr (f.haveAt (2*a+j) (by omega) (by omega))]
    cases ink P (3*a+j) <;> decide
  refine (lowerBoard sz (CrestWord.certify eq e) f.toReady (fun y h=>Nat.le_of_lt (cap y h))).mp ?_
  rw [calculate,tip,onB.mpr (f.haveAt (2*a) (by omega) (by omega)),onB.mpr q0,
    offB.mpr (show ¬P (4*a) from fun p=>Nat.lt_irrefl _ (cap _ p))]
  exact go m _ e z g (Bool.eq_iff_iff.mpr (by simp only [joint,onB,link]))

theorem together (sz : Size a c k n) (ev : n%2=0) (w : n+5≤k)
    (f : Room a c (3*a) P) (q0 : P (3*a)) (q1 : ¬P (3*a+1))
    (cap : ∀ y, P y → y<4*a) (missing : hole a P (n+1))
    (link : P (3*a+n) ↔ P (3*a+(n-1))) (hn : hole a P (k+n))
    (d : total a k n P=0 ∨ total a k n P=2) : Loss a c off P := by
  refine read sz ev w f q0 cap missing link (by omega) ?_
  rintro m s rfl z g uv
  rw [header]
  rw [show 3+2*m+3-1=3+2*m+2 by omega] at uv
  apply runIn (z:=false) m (fun j l u=>g _ l (by omega)) q1
  apply entry z (g _ (by omega) (by omega)) (g _ (by omega) (by omega))
    (g _ (by omega) (by omega)) _ uv
  · rw [←pieces a k m P (by omega)]
    simp only [List.mem_cons,List.not_mem_nil,or_false];exact d
  exact offB.mpr (by rw [Nat.add_assoc];exact hn)

#print axioms together
end Incline
end
end Current.Wide.Arch.CrestPass
