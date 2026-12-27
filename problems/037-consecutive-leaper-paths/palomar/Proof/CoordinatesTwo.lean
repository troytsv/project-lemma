module

public import Proof.EdgesHere
public import Proof.RankGraph

@[expose] public section
namespace Thin.Loss
open Fold Crown ThinWrap
variable {r a : Int} {p q : Dot}

def H (p : Dot) : Dot := (2*p.1,2*p.2-1)
def Vsite (q : Dot) : Dot := (2*q.1+1,2*q.2-2)
def readH (x : Dot) : Dot := (x.1/2,(x.2+1)/2)
def readV (x : Dot) : Dot := (x.1/2,x.2/2+1)
def diamond (r : Int) := rect 0 1 r (r+1)
def X (r : Int) := rect 0 2 r (r-1)
def Y (r : Int) := rect 0 2 (r+1) (r-2)

@[simp] theorem backH (p : Dot) : readH (H p)=p := by
  simp only [readH,H,Prod.ext_iff];omega
@[simp] theorem backV (q : Dot) : readV (Vsite q)=q := by
  simp only [readV,Vsite,Prod.ext_iff];omega

theorem onH : box r (H p) ↔ inked r 2 p := by simp only [H,box,inked];omega
theorem onV : box r (Vsite q) ↔ diamond r q := by simp only [Vsite,box,diamond,rect];omega
theorem toH (b : box r p) (e : p.1%2=0) : H (readH p)=p := by
  unfold box at b;simp only [H,readH,Prod.ext_iff];omega
theorem toV (b : box r p) (e : p.1%2≠0) : Vsite (readV p)=p := by
  unfold box at b;simp only [Vsite,readV,Prod.ext_iff];omega
theorem diagHV : diag (H p) (Vsite q) ↔
    q.1≤p.1 ∧ p.1≤q.1+1 ∧ (q.2=p.2 ∨ q.2=p.2+1) := by
  simp only [diag,H,Vsite];omega
theorem deepH : deep r (H p) ↔ Y r p ∧ 0<p.1 ∧ p.1<r := by
  simp only [deep,H,Y,rect];omega
theorem deepV : deep r (Vsite q) ↔ X r q ∧ 0<q.1 ∧ q.1<r-1 := by
  simp only [deep,Vsite,X,rect];omega
theorem points (h : Y r p) : inked r 2 p := by unfold Y rect at h;unfold inked;omega
theorem ringed (h : X r q) : diamond r q := by unfold X rect at h;unfold diamond rect;omega
theorem avail (h : diamond r q) : Key r (r+2) q := by unfold diamond rect at h;unfold Key;omega

namespace Board
variable (B : Board r 2 a)
def tick (x : Dot) := if x.1%2=0 then B.mark (readH x) else B.aux (readV x)
def grid := chain r B.tick

theorem mstamp (p : Dot) : B.tick (H p) = B.mark p :=
  (ite_eq_left (show (H p).1%2=0 by simp [H])).trans (congrArg B.mark (backH p))

theorem vstamp (p : Dot) : B.tick (Vsite p) = B.aux p :=
  (ite_eq_right (show ¬(Vsite p).1%2=0 by simp only [Vsite];omega)).trans
    (congrArg B.aux (backV p))

theorem forest : Forest r B.grid := by
  apply chain_forest
  intro x y b v e f h
  by_cases k : x.1%2=0
  · have u := toH b k
    have w := toH v (e.symm.trans k)
    have s : inked r 2 (readH x) := onH.mp (u.symm ▸ b)
    have t : inked r 2 (readH y) := onH.mp (w.symm ▸ v)
    have eq := B.mi (B.dark s) (B.dark t)
      (by rw [← B.mstamp,← B.mstamp,u,w];exact h)
    exact u.symm.trans ((congrArg H eq).trans w)
  have u := toV b k
  have w := toV v (by omega)
  have s : diamond r (readV x) := onV.mp (u.symm ▸ b)
  have t : diamond r (readV y) := onV.mp (w.symm ▸ v)
  have eq := B.ai (avail s) (avail t)
    (by rw [← B.vstamp,u];exact f)
    (by rw [← B.vstamp,← B.vstamp,u,w];exact h)
  exact u.symm.trans ((congrArg Vsite eq).trans w)

theorem actual (e : B.grid (H p) (Vsite q)) : B.chosen p q := by
  unfold grid chain at e
  rw [B.mstamp,B.vstamp] at e
  exact ⟨B.dark (onH.mp e.1),avail (onV.mp e.2.1),e.2.2.2.2⟩

theorem visit (w : inked r 2 p) (v : diamond r q) (e : B.chosen p q) :
    B.grid (H p) (Vsite q) := by
  have t := B.travel e w
  have b := v
  unfold diamond rect at b
  have := B.hr
  unfold grid chain
  rw [B.mstamp,B.vstamp]
  exact ⟨onH.mpr w,onV.mpr v,diagHV.mpr (by omega),B.pos e.1,e.2.2⟩

theorem within (w : Y r p) (e : B.chosen p q) : X r q := by
  have t := B.travel e (points w)
  unfold Y rect at w
  unfold X rect
  omega

theorem doubleM (w : Y r p) : Double B.grid (H p) := by
  obtain ⟨x,y,n,l,u⟩ := B.paired (B.dark (points w))
  exact ⟨Vsite x,Vsite y,fun e => n (by simpa using congrArg readV e),
    B.visit (points w) (ringed (B.within w l)) l,B.visit (points w) (ringed (B.within w u)) u⟩

end Board
end Thin.Loss
