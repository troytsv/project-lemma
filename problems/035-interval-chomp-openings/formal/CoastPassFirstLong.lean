import CoastPassLongPlay
import CoastPassScreen
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Bay
open Narrow Shore Screen.DuoPass

theorem firstLong (s:Bounds a c k n) : First a c k n := by
  intro x p q d j l u
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  let P:=back a c x (j+1) (fun t=>rest a n x p q t ∨ t=j)
  have op:x=a ∨ x=a-2 ∨ x=a-1:=d.elim (fun v=>.inl v.1) (fun v=>.inr v.1)
  have g:Wing.Dock a c k P := by
    refine Wing.supported s (by omega) (by omega) ?_
    intro t v;unfold rest band at v;omega
  have top (z) (v:4*a<z) (b:z<5*a) : P z ↔ z≠4*a+(j+1) ∧ z≠4*a+x := by
    unfold P back;rw [and_iff_right b,and_iff_right (prepared s _ (by omega))];omega
  have upper (z) (v:5*a≤z): P z ↔ ((x≠a ∨ z≠5*a) ∧ (z<5*a+(n-2) ∨
      z=5*a+(n-2) ∧ p ∨ z=5*a+(n-1) ∧ q)) ∨ z=5*a+j :=by
    unfold P back rest band
    rw [or_iff_right (by rintro ⟨d,_⟩;omega),and_iff_right v]
    dsimp only
    rw [show z-5*a≠0 ↔ z≠5*a by omega,show z-5*a<n-2 ↔ z<5*a+(n-2) by omega,
      show z-5*a=n-2 ↔ z=5*a+(n-2) by omega,show z-5*a=n-1 ↔ z=5*a+(n-1) by omega,
      show z-5*a=j ↔ z=5*a+j by omega]
  have b:P (5*a) ↔ x≠a:=by rw [upper _ (by omega)];omega
  have full(t)(v:1≤t)(w:t≤n):P (4*a+t):=(top _ (by omega) (by omega)).mpr (by omega)
  have counts (z) (v:4*a<z) (w:z≤4*a+k+3) :
      pop P z (5*a+1) = 5*a-z-(if z≤4*a+(j+1) then 1 else 0) := by
    rw [grow _ (by omega)]
    have hi : z<4*a+x :=by omega
    by_cases r:z≤4*a+(j+1)
    · rw [ite_eq_left r]
      by_cases h:x=a
      · rw [bit0 (mt b.mp (by omega)),holeCount P (i:=4*a+(j+1)) (by omega:z≤5*a) (by omega) r
          (by intro t l u;rw [top t (by omega) u];omega)]
        split <;>omega
      rw [bit1 (b.mpr h)]
      have :=twoHoles (P:=P) r (by omega:4*a+(j+1)<4*a+x) (by omega:4*a+x<5*a)
        (by intro t l u;exact top _ (by omega) u)
      omega
    rw [ite_eq_right r,holeCount P (i:=4*a+x) (by omega:z≤5*a) (by omega) (by omega)
      (by intro t l u;rw [top t (by omega) u];omega)]
    by_cases h:x=a
    · rw [bit0 (mt b.mp (by omega))];split <;>omega
    rw [bit1 (b.mpr h)];split <;>omega
  refine Long.loss (P:=P) s ⟨⟨g.floor,fun _ p=>by have :=g.cap _ p;omega,
    full _ (by omega) (by omega),.inl (full _ (by omega) (by omega)),.inl (full _ (by omega) (by omega)),
    ?_⟩,full,(top _ (by omega) (by omega)).mpr (by omega),?_,?_,?_,?_⟩
  · rw [counts _ (by omega) (by omega)];split <;>omega
  · intro t v w e
    rw [grow _ (by omega)]
    by_cases h:x=a
    · rw [bit0 (mt b.mp (by omega)),popfull (by intro t l u;rw [top t (by omega) u];omega)]
      omega
    rw [bit1 (b.mpr h),holeCount P (i:=4*a+x) (by omega:4*a+k+t+1≤5*a)
      (by omega) (by omega) (by intro t l u;rw [top t (by omega) u];omega)]
    split <;>omega
  · intro t;have :=b.mp t
    refine ⟨x-k,j+1,by omega,by omega,by omega,?_⟩
    intro z l u;rw [top z l u];omega
  · rw [Gap.add P (by omega:5*a+1≤5*a+n) (by omega:5*a+n≤6*a),
      popSingle (by omega:5*a+n≤5*a+j) (by omega) ((upper _ (by omega)).mpr (by omega))
        (by intro z l u v;rw [upper z (by omega)] at v;omega),b,
      show 5*a+n=5*a+(n-2)+1+1 by omega,grow _ (by omega),grow _ (by omega),
      popfull (by intro z l u;rw [upper z (by omega)];omega)]
    have r : P (5*a+(n-2)) ↔ p:= by rw [upper _ (by omega),
      or_iff_left (by omega),and_iff_right (by omega),or_iff_right (by omega),
      or_iff_left (by rintro ⟨g,_⟩;omega),and_iff_right rfl]
    have t : P (5*a+(n-2)+1) ↔ q:= by rw [upper _ (by omega),
      or_iff_left (by omega),and_iff_right (by omega),or_iff_right (by omega),
      or_iff_right (by rintro ⟨g,_⟩;omega),and_iff_right (by omega)]
    rcases d with ⟨b,e⟩|⟨z,o,v⟩
    · by_cases g:p
      · rw [bit1 (r.mpr g),bit1 (t.mpr (e.mp g))];omega
      rw [bit0 (mt r.mp g),bit0 (mt t.mp (mt e.mpr g))];omega
    rw [bit0 (mt r.mp o),bit1 (t.mpr v)];omega
  intro t z l pz
  rw [upper _ (by omega)] at pz
  exact ⟨(upper _ (by omega)).mpr (by omega),fun r u p=>by rw [upper _ (by omega)] at p;omega⟩
#print axioms firstLong
end Bay
end
end Screen.Coast
