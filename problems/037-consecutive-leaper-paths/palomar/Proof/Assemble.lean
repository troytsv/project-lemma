module

public import Proof.Linearize
public import Proof.Cap
public import Proof.Straight
public import Proof.Seed

@[expose] public section
namespace Thin.Wide
open Site

variable {r n a : Nat} {l t : Int} {H : Lines}

theorem cap_exists {r p : Int} (d : Size r l t) (lo : 0≤p) (hi : p<2) :
    ∃ R, Cap r l t p R := by
  rcases (show p=0 ∨ p=1 by omega) with rfl|rfl
  · exact cap_even d
  obtain ⟨R,h⟩ := cap_even d.flip
  exact ⟨_,h.flip d.step⟩

theorem fabric_exists (d : Size r l t) (width : (n:Int)=4*r+4+l+t) (ha : a<2)
    (main : Hub r l t H) : Nonempty (Fabric r n a l t) := by
  have step := d.step
  obtain ⟨U,e⟩ := cap_exists (p:=lineParity a l 0) d
    (by unfold lineParity; omega) (by unfold lineParity; omega)
  obtain ⟨V,f⟩ := cap_exists (p:=lineParity a l r) d
    (by unfold lineParity; omega) (by unfold lineParity; omega)
  have rows (k : Nat) := plain_exists (p:=lineParity a l (k+1)) d
    (by unfold lineParity; omega) (by unfold lineParity; omega)
  let R (k : Nat) := if k=0 then U else if k=1 then H else
    if k=r-1 then V else Classical.choose (rows k)
  refine ⟨⟨d,width,ha,R,?_,?_,?_,?_⟩⟩
  · simp only [R,ite_true]; exact e
  · simp only [R,ite_eq_right (show r-1≠0 by omega),ite_eq_right (show r-1≠1 by omega),ite_true]
    exact f
  · simp only [R,ite_eq_right (show 1≠(0:Nat) by decide),ite_true]; exact main
  intro k lo hi
  simp only [R,ite_eq_right (show k≠0 by omega),ite_eq_right (show k≠1 by omega),
    ite_eq_right (show k≠r-1 by omega)]
  exact Classical.choose_spec (rows k)

theorem Fabric.finish (F : Fabric r n a l t) {x : Nat}
    (lo : l≤x) (hi : (x:Int)<2*r+2+l) (col : (a*r+x)%2=a) :
    EndBand r n a x (2*r+2) := by
  have ha := F.tone
  have hr := F.large
  obtain ⟨A,S,E⟩ := F.ring
  have contact := F.pin_edge (k:=1) (by omega) F.join.contact
  unfold Fabric.tileMark at contact
  rw [show (-l+l).toNat=0 by omega,show ((r:Int)-l+l).toNat=r by omega] at contact
  obtain ⟨k,hk,w,u⟩ : ∃ k : Nat, k≠1 ∧ F.edge (mark (a*r) x) (aux k (x+r+1)) ∧
      F.edge (mark (a*r) (x+(2*r+2))) (aux k (x+r+1)) := by
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
    · rw [Nat.zero_mul] at col ⊢
      exact ⟨0,by decide,F.lit (by omega) (by omega) (by omega) F.top lo hi col⟩
    rw [Nat.one_mul] at col ⊢
    exact ⟨r-1,by omega,F.lit (by omega) (by omega) (by omega) F.bot lo hi col⟩
  exact ⟨A,_,1,k,x+r+1,S,(E _ _).mpr contact,⟨(E _ _).mpr w,(E _ _).mpr u,
    by intro e; have := (mark.inj e).2; omega⟩,.inl (Ne.symm hk)⟩

/-- A single unsigned layer diagram is read in both physical families.
    The closed cuts are at the first even central column available, and
    r+1 to its right. The layer number separates either cut from the seam. -/
theorem seeds (d : Size r l t) (width : (n:Int)=4*r+4+l+t)
    (main : Hub r l t H) : TwoLists r n ∧ ClosedSeed r n := by
  have hr := d.step
  have hl := d.left
  let s := (l+l%2).toNat
  have sl : l ≤ (s:Int) ∧ (s:Int)≤l+1 ∧ s%2=0 := by dsimp only [s]; omega
  obtain ⟨one⟩ := fabric_exists (a:=0) d width (by decide) main
  obtain ⟨two⟩ := fabric_exists (a:=1) d width (by decide) main
  exact end_seed (s:=s) (d:=2*r+2) (by omega)
    (one.finish sl.1 (by omega) (by rw [Nat.zero_mul]; omega))
    (two.finish (by omega) (by omega) (by rw [Nat.one_mul]; omega))

end Thin.Wide
