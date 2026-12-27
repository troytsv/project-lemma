import EightQuietStep
namespace Interval.Eight.Quiet
noncomputable section
open Cube
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000
variable {a j t x y z i n b r d m w : Nat} {P Q : Board} {J : Mark}

variable {s : State} {B : Data}

theorem win (ha : 31≤a) (law : Law a J B) (verified : (set0 B).all (checkStep B)=true)
    (v : Decode a P s) (p : 4≤pop P 6 (a-16)) (q : pop P 6 (a-7)%2=0)
    (h : goal B s) : Loss a 8 J P := by
  induction k:count P (2*a) using Nat.strongRecOn generalizing s P with
  | ind _ ih =>
    unfold goal at h
    split at h
    case isFalse =>
      next e=>
        simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at e
        exact law.floor v.low (by omega) (terminal v e.1 e.2) q h
    have ok:=List.all_eq_true.mp verified _ (of_decide_eq_true h)
    simp only [checkStep,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_true,
      List.all_eq_true,List.mem_range,Bool.or_eq_true] at ok
    obtain ⟨⟨quiet,i,l,live,start⟩,check⟩:=ok
    refine recursion.mpr ⟨by rw [law.mark v.low (by omega),quiet];decide,?_⟩
    rintro ⟨x,px,r⟩
    by_cases c : 6≤x ∧ x<a-7
    · let R:=cut a 8 P x
      have w:=v.low.center (by omega) c.1 c.2
      have step : R (spot a i) := by rw [spot,ite_eq_left l];exact (w.read _ l).mp live
      refine (recursion.mp r).2 ⟨_,step,?_⟩
      rw [spot,ite_eq_left l]
      apply law.floor (w.hit (by omega) l live) _ _ _ start
      · rw [show cell a i=spot a i by rw [spot,ite_eq_left l]]
        rw [timeEq ha (by omega) (by omega)]
        by_cases a0:x<a-16
        · have :=popDrop (Q:=R) c.1 a0 px (by
            intro z l r;unfold R cut;apply and_congr_right;intro;unfold D;omega)
          unfold R at this;omega
        have :=popEq (l:=6) (r:=a-16) (P:=R) (Q:=P)
          (by intro z l r;apply and_iff_left;unfold D;omega)
        unfold R at this;omega
      · intro z y
        have h0 : ¬D a 8 x z:=y.1.2
        have :=v.roof _ y.1.1;unfold D at h0;omega
      rw [show cell a i=spot a i by rw [spot,ite_eq_left l]]
      rw [timeEq ha (by omega) (by omega)]
      have :=popDrop (Q:=cut a 8 P x) c.1 c.2 px (by
        intro z l r;unfold cut;apply and_congr_right;intro;unfold D;omega)
      omega
    have xq:=v.roof _ px
    obtain ⟨y,b,rfl⟩ : ∃ y,y<21 ∧ x=spot a y := by
      by_cases l:x<6
      · exact ⟨x,by omega,by unfold spot cell;split <;>first | omega | split <;>omega⟩
      by_cases u:x<a+6
      · exact ⟨x-(a-13),by omega,by unfold spot cell;split <;>first | omega | split <;>omega⟩
      rcases xq with xq|xq|xq
      · omega
      · exact ⟨19,by decide,by simpa [spot] using xq⟩
      exact ⟨20,by decide,by simp [spot];omega⟩
    have live0 :=(v.pos ha b).mpr px
    have v1:=v.step ha b live0
    have p1:4≤pop (cut a 8 P (spot a y)) 6 (a-16) :=by rw [timeEq ha b (by omega)];exact p
    have q1:pop (cut a 8 P (spot a y)) 6 (a-7)%2=0 :=by rw [timeEq ha b (by omega)];exact q
    rcases check y b with (x|x)|⟨z,w,live1,h⟩
    · rw [x] at live0;contradiction
    · exact (recursion.mp r).1 ((law.mark v1.low (by omega)).mpr x)
    have dec:=size_down (Q:=duo a 8 P (spot a y) (spot a z)) (fun _ q=>q.1.1) px
      (fun q=>q.1.2 (.inl rfl)) (2*a) (by omega)
    refine (recursion.mp r).2 ⟨_,(v1.pos ha w).mp live1,ih _ (k ▸ dec) (v1.step ha w live1) ?_ ?_ h rfl⟩
    · rw [timeEq ha w (by omega)];exact p1
    rw [timeEq ha w (by omega)];exact q1
#print axioms win

end
end Interval.Eight.Quiet

