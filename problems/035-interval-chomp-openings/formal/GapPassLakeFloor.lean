import GapPassLakeRead
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
open Current Current.Wide.Crest Current.Wide.Arch.CrestWord
namespace Bay
open Lake
variable {h : Nat} {f : Nat → Joint} {w z₀ : Tag}


theorem glyphAlt {j : Nat} {α β γ δ : Prop}
    (q : P (3*a+tw j) ↔ α) (d : P (2*a+j) ↔ β)
    (y : P (3*a+k+j) ↔ γ) (u : P (2*a+k+j) ↔ δ) :
    Glyph (alt (joint a k P) j) α β γ δ :=
  ⟨onB.trans q,onB.trans d,onB.trans y,onB.trans u⟩

theorem rangeTw (l:4≤m) (u:j≤m):tw j≤m:=by unfold tw;repeat' first|omega|split

structure Pattern (a c k m h r : Nat) (P : Board) : Prop where
  f : Ready a c P
  u : r≤m
  wave : Ripple (fun j=>P (3*a+k+j)) h r
  d : ∀ x, 2*a≤x → x<3*a → (P x ↔ x≤2*a+k+r)
  q : ∀ j, j≤k → (P (3*a+j) ↔ j≠1 ∧ j≠4)
  top : ∀ j, r<j → j≤m → ¬P (3*a+k+j)
  cap : ∀ x, P x → 4*a≤x → 4*a+k+5≤x ∧ x<4*a+k+h
  ev : ys a k P%2=0

variable (s : Bounds a c k m) (B : Pattern a c k m h r P)
include s B


theorem Pattern.floor : Loss a c off (Lake.trim a P) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=B.u;have :=B.wave.lo;have :=B.wave.hi
  have f : Ready a c (Lake.trim a P) := by
    refine ⟨⟨fun y p=>B.f.ok.1 y p.1,?_⟩,fun x l u=>⟨B.f.gen _ l u,by omega⟩⟩
    rintro y ⟨p,d⟩ x g u t
    exact ⟨B.f.ok.2 _ p x g u t,by omega⟩
  have d (j) (u : j<a) : Lake.trim a P (2*a+j) ↔ j≤k+r := by
    rw [Lake.trim,B.d _ (by omega) (by omega)];omega
  have q (j) (u : j≤k) : Lake.trim a P (3*a+j) ↔ j≠1 ∧ j≠4 := by
    rw [Lake.trim,B.q _ u];omega
  have g (j) (u : j≤m) : Lake.trim a P (3*a+k+j) ↔ P (3*a+k+j) := and_iff_left (by omega)
  refine Bay.read (w:=.base) (p:=Lake.blank) s f (fun _ h=>h.2)
    ((d 0 (by omega)).mpr (by omega)) ((q 0 (by omega)).mpr (by omega))
    (by omega) B.u B.wave.en (rightLine s ?_) (Bay.normal (.inl (onB.mpr ((q 2 (by omega)).mpr (by omega))))) (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro j l u;rw [slotBoth,q _ u,d _ (by omega)];omega
  · intro j l u
    simp only [joint,Lake.blank,Joint.mk.injEq,onB,offB]
    rw [q _ (by omega),d _ (by omega),g _ u,Nat.add_assoc (2*a) k,d _ (by omega)]
    exact ⟨by omega,by omega,B.top _ l u,by omega⟩
  apply Good.change (w:=.pairs)
  · refine plain B.wave ?_
    intro j l u;exact glyphAlt (by rw [q (tw j) (rangeTw (by omega) (by omega))];unfold tw;repeat' first|omega|split) (by rw [d _ (by omega),iff_true];omega) (g _ (by omega))
      (by rw [Nat.add_assoc,d _ (by omega),iff_true];omega)
  · intro j u;exact List.mem_cons_of_mem (.base,Lake.blank,Lake.blank) u
  exact fun _ u=>u

theorem Pattern.clear (l : x<4*a) (gone : ∀ y, P y → 4*a≤y → D a c x y) :
    ¬goodAt a c off P x := by
  have t : cut a c P x=cut a c (Lake.trim a P) x := by
    funext y;apply propext
    exact ⟨fun p=>⟨⟨p.1,Nat.lt_of_not_ge (fun d=>p.2 (gone _ p.1 d))⟩,p.2⟩,fun p=>⟨p.1.1,p.2⟩⟩
  rintro ⟨p,d⟩
  exact (Interval.recursion.mp (Pattern.floor s B)).2 ⟨_,⟨p,l⟩,by rwa [←t]⟩

#print axioms Pattern.floor

end Bay
end
end Screen.DuoPass.FifthHigh
