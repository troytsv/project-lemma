module

public import Lemma029.PolarCount

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Binary
variable {A : Type} [AddCommGroup A] [Fintype A]
variable {Q : A → Bit} {r : ℝ}

theorem flipFix (h : Form Q r) {z x : A} (hz : Q z ≠ 0) (a : bil Q x z = 0) :
    flipAt h z x = x := by
  change switchAt Q z x = x
  apply ite_eq_right
  intro t
  rw [bil,t,twoBit,zero_add] at a
  exact hz a

theorem flipGood (h : Form Q r) {z : A} (hz : Q z ≠ 0) (x : Node Q) :
    Q (flipAt h z x.val) = 0 ∧ flipAt h z x.val ≠ 0 := by
  constructor
  · change Q (switchAt Q z x.val) = 0
    unfold switchAt; split
    · exact Eq.trans (by assumption) x.property.1
    · exact x.property.1
  · have fix := flipFix h hz (x:=0) (by rw [bsymm,bzero h])
    exact fun t => x.property.2 ((flipAt h z).injective (t.trans fix.symm))

def onNode (h : Form Q r) {z : A} (hz : Q z ≠ 0) : Equiv.Perm (Node Q) where
  toFun x := ⟨flipAt h z x.val,flipGood h hz x⟩
  invFun x := ⟨flipAt h z x.val,flipGood h hz x⟩
  left_inv x := Subtype.ext (twice h z x.val)
  right_inv x := Subtype.ext (twice h z x.val)

theorem polarIso (h : Form Q r) {z : A} (hz : Q z ≠ 0) :
    preserves (collinear Q) (onNode h hz) := by
  intro x y
  refine and_congr (not_congr (onNode h hz).injective.eq_iff) ?_
  have e := keeps h z hz x.val y.val
  unfold linked at e
  exact not_iff_not.mp e

def mapsFixing (f : A) (x y : Node Q) : Prop :=
  ∃ p : Equiv.Perm (Node Q), preserves (collinear Q) p ∧ p x = y ∧ ∀ w : Node Q, w.val=f → p w=w

theorem slideNode (h : Form Q r) {x y : Node Q} {f : A}
    (fx : bil Q f x.val=0) (fy : bil Q f y.val=0) (nz : bil Q x.val y.val ≠ 0) :
    mapsFixing f x y := by
  have t : Q (x.val + y.val) ≠ 0 := by simpa only [bil,x.property.1,y.property.1,add_zero] using nz
  refine ⟨onNode h t,polarIso h t,?_,?_⟩
  · apply Subtype.ext
    change switchAt Q (x.val+y.val) x.val = y.val
    simp [switchAt,← add_assoc,h.two,x.property.1,y.property.1]
  · intro w e
    apply Subtype.ext
    exact flipFix h t (by rw [e,badd' h,fx,fy,zero_add])

theorem viaNode (h : Form Q r) {x y : Node Q} {f : A}
    (fx : bil Q f x.val=0) (_fy : bil Q f y.val=0)
    (nx : x.val ≠ f) (ny : y.val ≠ f) (xy : bil Q x.val y.val = 0) :
    ∃ w : Node Q, bil Q f w.val=0 ∧ bil Q x.val w.val ≠ 0 ∧ bil Q w.val y.val ≠ 0 := by
  obtain ⟨a,fa,xa,ya⟩ := twoFunctionals h x.property.2 y.property.2 nx ny
  have pick : ∃ b, Q b=0 ∧ bil Q f b=0 ∧ bil Q x.val b ≠ 0 ∧ bil Q y.val b ≠ 0 := by
    by_cases eq : Q a=0
    · exact ⟨a,eq,fa,xa,ya⟩
    refine ⟨x.val+a,?_,by rw [badd' h,fx,fa,zero_add],
      by rw [badd' h,bself h,zero_add]; exact xa,?_⟩
    · have q : ∀ i j : Bit, i≠0 → j+i≠0 → j=0 := by decide +kernel
      exact q _ _ eq (by simpa only [bil,x.property.1,add_zero] using xa)
    · rw [badd' h,bsymm Q y.val x.val,xy,zero_add]; exact ya
  obtain ⟨b,z,bf,bx,by'⟩ := pick
  have ne : b≠0 := by rintro rfl; exact bx (bzero h _)
  exact ⟨⟨b,z,ne⟩,bf,bx,by rw [bsymm]; exact by'⟩

theorem stabilizer (h : Form Q r) {x y : Node Q} {f : A}
    (fx : bil Q f x.val=0) (fy : bil Q f y.val=0) (nx : x.val ≠ f) (ny : y.val ≠ f) :
    mapsFixing f x y := by
  by_cases xy : bil Q x.val y.val=0
  · obtain ⟨w,fw,xw,wy⟩ := viaNode h fx fy nx ny xy
    obtain ⟨p,hp,px,pc⟩ := slideNode h (x:=x) (y:=w) fx fw xw
    obtain ⟨q,hq,qw,qc⟩ := slideNode h (x:=w) (y:=y) fw fy wy
    refine ⟨p.trans q,?_,by rw [Equiv.trans_apply,px,qw],?_⟩
    · intro a b; simp only [Equiv.trans_apply,hq _ _,hp _ _]
    · intro t e; rw [Equiv.trans_apply,pc t e,qc t e]
  exact slideNode h fx fy xy

omit [Fintype A] in
theorem stepZero {x y : Node Q} (e : collinear Q x y) : bil Q x.val y.val = 0 := by
  simp only [bil,e.2,x.property.1,y.property.1,add_zero]

theorem polarArcs (h : Form Q r) : arcs (collinear Q) := by
  intro x y u v xy uv
  obtain ⟨p,hp,px,_⟩ := stabilizer h (x:=x) (y:=u) (f:=0)
    (by rw [bsymm,bzero h]) (by rw [bsymm,bzero h]) x.property.2 u.property.2
  have g := (hp x y).mpr xy
  rw [px] at g
  obtain ⟨q,hq,qy,qc⟩ := stabilizer h (x:=p y) (y:=v) (f:=u.val)
    (stepZero g) (stepZero uv) (fun e => g.1 (Subtype.ext e.symm)) (fun e => uv.1 (Subtype.ext e.symm))
  refine ⟨p.trans q,?_,by rw [Equiv.trans_apply,px,qc u rfl],qy⟩
  intro a b; simp only [Equiv.trans_apply,hq _ _,hp _ _]

theorem nodeGood (h : Form Q r) (large : 8 < (Fintype.card A:ℝ) + 2*r) :
    Good (collinear Q) (((Fintype.card A:ℝ)+2*r-8)/4) := by
  refine ⟨?_,by linarith,polarArcs h,reg h,faithful h large⟩
  exact fun i j e => ⟨Ne.symm e.1,by rw [add_comm]; exact e.2⟩

end Binary

end NutInc
