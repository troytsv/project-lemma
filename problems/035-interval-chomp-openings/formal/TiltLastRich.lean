import TiltLastClasp
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Tilt
open UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000



structure Rich (a c k m j : Nat) (P : Board) : Prop extends Live a c k m j P where
  back : P (3*a+(m-3))

def poke (a c m : Nat) (P : Board) := duo a c P (3*a-2) (3*a+(m+1))
def pick (a c : Nat) (P : Board) := duo a c P (3*a-2) (4*a-3)

theorem Rich.lowAt (s : Bounds a c k m) (u : Rich a c k m j P) :
    lo a P (m-3)=lo a P m := by
  have :=s.l
  unfold lo;rw [Rim.popAdd (CrestPass.hole a P) (j:=m-3+1) (r:=m+1) (by omega) (by omega)]
  rw [pop0 (l:=m-3+1) (fun z b h t=>t (u.tail _ (by omega) (by omega))),Nat.add_zero (pop _ _ _)]

theorem Rich.highAt (s : Bounds a c k m) (u : Rich a c k m j P)
    (light : P (4*a-3)) : hi a k P m=hi a k P (m-3)+2 := by
  have :=s.l;have :=s.sum;have :=s.offset;have :=s.w
  unfold hi
  rw [Rim.popAdd _ (j:=k+(m-3)+1) (by omega) (by omega),
    Rim.popAdd _ (l:=k+(m-3)+1) (j:=k+(m-2)+1) (by omega) (by omega)]
  have hm :=u.top;have hp :=u.pen
  rw [pop0 (l:=k+(m-3)+1) (by
      intro z l h f;exact f (by rw [show 3*a+z=4*a-3 by omega];exact light)),Nat.zero_add,
    popfull (l:=k+(m-2)+1) (by
      intro z l h p
      rcases (show 3*a+z=3*a+k+m ∨ 3*a+z=3*a+k+(m-1) by omega) with e|e
      · exact hm (e ▸ p)
      exact hp (e ▸ p))]
  omega

theorem Rich.pokeEq (s : Bounds a c k m) (u : Rich a c k m j P) (r : x<4*a) :
    poke a c m P x ↔ P x ∧ x≠3*a-2 ∧ x≠3*a+(m+1) := by
  have :=s.l;have :=s.sum;have :=s.offset;have :=s.w
  unfold poke;rw [duo_eq];refine and_congr_right fun p=>?_
  have h : x≠3*a+k+m := by rintro rfl;exact u.top p
  have t : x≠3*a+k+(m-1) := by rintro rfl;exact u.pen p
  unfold Gone D;omega

theorem Rich.pickEq (s : Bounds a c k m) (u : Rich a c k m j P) (r : x<4*a) :
    pick a c P x ↔ P x ∧ x≠3*a-2 ∧ x≠4*a-3 := by
  have :=s.l;have :=s.sum;have :=s.offset;have :=s.w
  unfold pick;rw [duo_eq];refine and_congr_right fun p=>?_
  have h : x≠3*a+k+m := by rintro rfl;exact u.top p
  have t : x≠3*a+k+(m-1) := by rintro rfl;exact u.pen p
  unfold Gone D;omega

theorem Rich.pickUp (s : Bounds a c k m) (u : Rich a c k m j P)
    (low : lo a P m%2=0) (light : P (4*a-3)) : Shed a c k m (pick a c P) := by
  have :=s.l;have :=s.sum;have :=s.offset;have :=s.w;have :=u.lead.low
  refine ⟨⟨(u.f.keep s.toSize (by omega : 2*a≤3*a-2)).keep s.toSize (by omega),
    fun _ p=>u.cap _ p.1.1,(u.pickEq s (by omega)).mpr ⟨u.q,by omega,by omega⟩,
    fun p=>u.lead.first _ (by omega) (by omega) p.1.1,?_,?_,?_⟩,?_,?_,?_⟩
  · intro i r;rw [u.pickEq s (by omega),u.row _ (by omega) (by omega)];omega
  · intro i l r;exact (u.pickEq s (by omega)).mpr ⟨u.tail i l r,by omega,by omega⟩
  · intro i l r p
    rcases (show i=m ∨ i=m-1 ∨ i=m-2 by omega) with e|e|e
    · subst i;exact u.top p.1.1
    · rw [e] at p;exact u.pen p.1.1
    have :=(u.pickEq s (by omega)).mp p;omega
  · have e : lo a (pick a c P) m=lo a P m := by
      apply holeEq;intro z b h;rw [u.pickEq s (by omega)];apply and_iff_left;omega
    rw [e];exact low
  · have e : hi a k P m+1=hi a k (pick a c P) m := by
      apply holeGain (x:=k+(m-2)) (by omega) (by omega)
        (by rw [show 3*a+(k+(m-2))=4*a-3 by omega];exact light)
      intro z b h;rw [u.pickEq s (by omega)];apply and_congr_right;intro;omega
    have :=u.parity;omega
  intro i b h;exact (u.pickEq s (by omega)).mpr ⟨u.mid i b h,by omega,by omega⟩

#print axioms Rich.pickUp

end Tilt
end
end Screen.DuoPass.FifthHigh

