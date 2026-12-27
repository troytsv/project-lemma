import GapPassWindMiddle
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

open CrestPass

open DuoPass.FifthHigh
namespace Wind
variable {h v b d : Nat}

variable {u:Nat} {g:Bool}
variable (s:Bounds a c k n) (p:State a c k n h r P)
include s p

/-- The UpperShelf generator response survives any odd last N index. -/
theorem State.first (l:2*a+k+2≤x) (u:x<2*a+k+r) :
    goodAt a c off (cut a c P x) (a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have :=s.odd
  have g (z) (b : 2*a≤z) (h : z≤2*a+k+r) : P z :=
    (p.row _ b (by omega)).mpr h
  have d : cut a c P x (2*a) := ⟨g _ (by omega) (by omega),by unfold D;omega⟩
  have e : cut a c P x (2*a+k+r) := ⟨g _ (by omega) (by omega),by unfold D;omega⟩
  have f : cut a c P x (3*a) := ⟨(p.low 0 (by omega)).mpr (by omega),by unfold D;omega⟩
  have v:=popDrop (Q:=cut a c P x) l (by omega : x<2*a+k+r+1) (g _ (by omega) (by omega)) (by
    intro y i h;unfold cut D;apply and_congr_right;intro;omega)
  rw [popfull (fun z b h=>g z (by omega) (by omega))] at v
  refine Relay.generator s.toSize (p.f.keep s.toSize (by omega)) (d:=false) (e:=true)
    ?_ ?_ ?_ (by rw [bit1 f];decide)
  · intro y i h _ a0
    have w : y=2*a := by
      by_cases z:2*a<y
      · exact False.elim (a0 _ (by omega) z d)
      omega
    simp;omega
  · intro y i h py a0
    have :=(p.row _ (by omega) h).mp py.1
    have w : y=2*a+k+r := by
      by_cases z:y<2*a+k+r
      · exact False.elim (a0 _ z (by omega) e)
      omega
    simp;omega
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · rw [Rim.popAdd _ (j:=2*a+k+r+1) (by omega) (by omega),pop0 (l:=2*a+k+r+1) (by
      intro z b h pz;have :=(p.row _ (by omega) h).mp pz.1;omega)]
    rw [show 2*a+k+(1+1)=2*a+k+2 by omega,Nat.add_zero];omega
  · rw [Nat.add_zero,popSingle (Nat.le_refl _) (by omega : 2*a<2*a+1) d
      (by intro;intros;omega)]
    rfl
  rw [pop0 (by intros;omega)]
  rfl

theorem State.peel (b:7≤h) (w:h<r) :
    cut a c P (2*a+k+r) (2*a+k+(r-1)) ∧
    State a c k n h (r-2) (duo a c P (2*a+k+r) (2*a+k+(r-1))) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let T:=duo a c P (2*a+k+r) (2*a+k+(r-1))
  have hi (j) (l:1≤j) (u:j≤n) : T (3*a+k+j) ↔ P (3*a+k+j) ∧ j≤r-2:=by
    unfold T duo cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
  refine ⟨⟨(p.row _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,
    show State a c k n h (r-2) T from ⟨(p.f.keep s.toSize (by omega)).keep s.toSize (by omega),
    by omega,?_,?_,?_,?_,?_,by intro;omega,fun z q=>p.cap z q.1.1,?_⟩⟩
  · intro z l u;unfold T duo cut D;rw [p.row z l u];omega
  · intro j u;unfold T duo cut D;rw [p.low j u];omega
  · intro j l u;rw [hi _ l (by omega),p.high _ l u];omega
  · intro j l u;rw [hi _ (by omega) u];exact fun p=>by have :=p.2;omega
  · intro w j l u e;rw [hi _ (by omega) (by omega),hi _ (by omega) (by omega),
      and_iff_left u,and_iff_left (by omega),p.blend w j l (by omega) e]
  unfold ys
  rw [popEq (Q:=P) (by intro z l u;exact ⟨fun t=>t.1.1,
    fun t=>by have :=p.cap _ t (by omega);exact ⟨⟨t,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
  exact p.parity

#print axioms State.first
#print axioms State.peel
end Wind
end
end Screen.Coast.GapPass
