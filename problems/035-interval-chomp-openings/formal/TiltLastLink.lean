import TiltLastRich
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



theorem Rich.read (s : Bounds a c k m) (u : Rich a c k m j P)
    (light : P (4*a-3)) (b : Bool)
    (f : Ready a c Q) (cap : ∀ z,Q z → z<4*a)
    (eq : ∀ z,z<4*a → (Q z ↔ P z ∧ z≠3*a-2 ∧ z≠3*a+(m+1) ∧
      (b=true → z≠3*a-3 ∧ z≠4*a-3)))
    (r : 3+2*n+3=m) :
    Loss a c off Q ↔ CrestRead.inside (joint a k P) Profile.right n (if b then 123 else 125)=1 := by
  have :=s.l;have :=s.sum;have :=s.offset;have :=s.w
  have lane : UpperShelf.Lane a k m Q := by
    refine ⟨?_,(eq _ (by omega)).mpr ⟨u.q,by omega,by omega,by omega⟩,cap,?_⟩
    · intro i b;rw [eq _ (by omega),u.row _ (by omega) (by omega)];omega
    intro i l b;rw [eq _ (by omega),and_iff_right (u.mid i l b)];omega
  have same (z) (h : z<4*a-3) (l : z<3*a-3 ∨ z≥3*a ∧ z≠3*a+(m+1)) : ink Q z=ink P z := by
    have t : Q z ↔ P z := by rw [eq _ (by omega)];apply and_iff_left;omega
    by_cases p : P z
    · rw [onB.mpr (t.mpr p),onB.mpr p]
    rw [offB.mpr (mt t.mp p),offB.mpr p]
  have link (i) (l : 1≤i) (v : i≤3+2*n) : joint a k Q i=joint a k P i := by
    unfold joint
    rw [same (3*a+i) (by omega) (by omega),same (2*a+i) (by omega) (by omega),
      same (3*a+k+i) (by omega) (by omega),same (2*a+k+i) (by omega) (by omega)]
  have last (i) (l : m-1≤i) (v : i≤m) : joint a k Q i=lost true := by
    simp only [joint,lost,Joint.mk.injEq,onB,offB]
    refine ⟨(eq _ (by omega)).mpr ⟨u.tail _ (by omega) v,by omega,by omega,by omega⟩,
      lane.d _ (by omega),?_,by rw [eq _ (by omega),u.row _ (by omega) (by omega)];omega⟩
    intro p
    rcases (show i=m ∨ i=m-1 by omega) with e|e
    · rw [e] at p;exact u.top ((eq _ (by omega)).mp p).1
    rw [e] at p;exact u.pen ((eq _ (by omega)).mp p).1
  have front : joint a k Q (3+2*n+1) = (if b then lost true else Profile.solid) := by
    have q := (eq (3*a+(3+2*n+1)) (by omega)).mpr
      ⟨u.tail _ (by omega) (by omega),by omega,by omega,by omega⟩
    rw [joint,onB.mpr q,onB.mpr (lane.d _ (by omega))]
    cases b
    · rw [onB.mpr ((eq _ (by omega)).mpr ⟨by rwa [show 3*a+k+(3+2*n+1)=4*a-3 by omega],by omega,by omega,by simp⟩),
        onB.mpr ((eq _ (by omega)).mpr ⟨(u.row _ (by omega) (by omega)).mpr (by omega),by omega,by omega,by simp⟩)]
      rfl
    have h : ¬Q (3*a+k+(3+2*n+1)) := by rw [eq _ (by omega)];simp;omega
    have t : ¬Q (2*a+k+(3+2*n+1)) := by rw [eq _ (by omega)];simp;omega
    rw [offB.mpr h,offB.mpr t];rfl
  rw [lane.read s f r,header,last _ (by omega) (by omega),last _ (by omega) (by omega),
    front,insideEq n _ link]
  have v : openAt (lost true) (lost true) (if b then lost true else Profile.solid) 16=
      (if b then 123 else 125) := by cases b <;> decide +kernel
  rw [v]

theorem Rich.last (s : Bounds a c k m) (u : Rich a c k m j P)
    (low : lo a P m%2=0) (light : P (4*a-3)) (no : ¬Loss a c off (poke a c m P)) :
    Clear a c k (pick a c P) (3*a-3) := by
  have :=s.l;have :=s.sum;have :=s.offset;have :=s.w;have :=s.e
  obtain ⟨n,r⟩ : ∃ n,3+2*(n+1)+3=m := ⟨(m-8)/2,by omega⟩
  have g :=u.pickUp s low light
  have res :=u.read (Q:=poke a c m P) s light false
    ((u.f.keep s.toSize (by omega : 2*a≤3*a-2)).keep s.toSize (by omega))
    (fun _ p=>u.cap _ p.1.1) (by intro z b;rw [u.pokeEq s b];simp) r
  have h : j≤3+2*n+2 := by
    by_cases b : m-3<j
    · exact (u.lead.first _ (by omega) b u.back).elim
    omega
  have unlit : hi a k P (m-3)%2=0 := by have :=u.highAt s light;have :=u.parity;omega
  have move := (claspRead n u.lead h (k:=k) (fun i l r'=>glyphAt
      ((u.row _ (by omega) (by omega)).mpr (by omega))
      ((u.row _ (by omega) (by omega)).mpr (by omega)))
      (by rw [show 3+2*n+2=m-3 by omega];exact u.back)
      (by rw [show 3+2*n+2=m-3 by omega,u.lowAt s];exact low)
      (by rw [show 3+2*n+2=m-3 by omega];exact unlit)).resolve_right (mt res.mpr no)
  refine ⟨3*a+(m+1),⟨g.mid _ (by omega) (by omega),by unfold D;omega⟩,
    fun _ _ _=>.inr (by unfold D;omega),
    (u.read s light true ((g.f.keep s.toSize (by omega : 2*a≤3*a-3)).keep s.toSize (by omega))
      (fun _ p=>g.cap _ p.1.1) ?_ r).mpr move⟩
  intro z b;unfold cut;rw [u.pickEq s b];simp only [true_implies,and_assoc]
  apply and_congr_right;intro p
  have h₁ : z≠3*a+k+m := by rintro rfl;exact u.top p
  have h₂ : z≠3*a+k+(m-1) := by rintro rfl;exact u.pen p
  unfold D;omega
#print axioms Rich.last

end Tilt
end
end Screen.DuoPass.FifthHigh

