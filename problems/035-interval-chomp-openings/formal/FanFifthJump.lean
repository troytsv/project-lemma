import FanFifthOneY
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo

theorem Wave.reduce (s : Bounds a c k m) (p : Wave a c k m P) (l:5≤u) (h:u≤m-2) (y:P (4*a+k+u))
    (v:P x) (b:x≤4*a)
    (clear:∀ z,cut a c P x z→z≤4*a ∨ z=4*a+k+u) : ¬goodAt a c off P x := by
  have d : cut a c (solo a k u P) x=cut a c P x:=by
    funext z;apply propext
    exact ⟨fun t=>⟨t.1.1,t.2⟩,fun t=>⟨⟨t.1,clear _ t⟩,t.2⟩⟩
  intro g
  exact (recursion.mp ((p.one s l h y).loss s)).2 ⟨x,⟨v,.inl b⟩,by rw [d];exact g.2⟩

theorem Wave.jump (s : Bounds a c k m) (p : Wave a c k m P) (v:P (3*a+i)) (l:5≤u) (h:u≤m-2)
    (y:cut a c P (3*a+i) (4*a+k+u))
    (firstY:∀ z, 5≤z → z<u → ¬cut a c P (3*a+i) (4*a+k+z))
    (key:i=3 ∨ i+1=u ∧ i%2=1 ∨ k+u<i ∧ i≤k+(m-2)) : ¬goodAt a c off P (3*a+i) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have lower (z) (w:cut a c P (3*a+i) z) (g:4*a<z) : 4*a+k+u≤z ∧ z≤4*a+k+(m-2) := by
    obtain ⟨b,d⟩:=(p.tail _ w.1).resolve_left (by omega)
    obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a+k≤z)
    exact ⟨Nat.le_of_not_gt (fun t=>firstY _ (by omega) (by omega) w),d⟩
  by_cases z:u=m-2 ∨ i=k+u+1
  · refine p.reduce s l h y.1 v (by omega) ?_
    intro z w;by_cases g:z≤4*a
    · exact .inl g
    have :=lower z w (by omega);have :=w.2;unfold D at this;omega
  have i4:i≠4:=by intro d;subst i;exact p.e v
  let j:=k+(u+1)
  have ok:=p.one s l h y.1
  have w:P (3*a+j):=p.high _ (by omega) (by omega)
  have jj : j=k+u+1:=by unfold j;omega
  obtain ⟨cut',line,odd,q⟩:=ok.toLine.keptPair (i:=i) (j:=j) s ⟨v,.inl (by omega)⟩
    ⟨w,.inl (by omega)⟩ (by unfold rear;omega) (by unfold rear;omega) (by omega) ok.odd
  have eq : Interval.duo a c P (3*a+i) (3*a+j)=Interval.duo a c (solo a k u P) (3*a+i) (3*a+j) := by
    funext z;apply propext
    refine ⟨fun b=>⟨⟨⟨b.1.1,?_⟩,b.1.2⟩,b.2⟩,fun b=>⟨⟨b.1.1.1,b.1.2⟩,b.2⟩⟩
    by_cases g:z≤4*a
    · exact .inl g
    have :=lower z b.1 (by omega);have :=b.2;unfold D at this;omega
  apply Answer.reject (y:=3*a+j)
  refine ⟨v,⟨w,cut'.2⟩,?_⟩;rw [eq]
  have twin (t) (b:5≤t) (v:t+1<u) (o:t%2=1) :
      Interval.duo a c (solo a k u P) (3*a+i) (3*a+j) (3*a+t) ↔
        Interval.duo a c (solo a k u P) (3*a+i) (3*a+j) (3*a+(t+1)) := by
    rw [q _ (by omega),q _ (by omega),ok.twin _ b v o]
    exact and_congr_right fun _=>by omega
  by_cases k:i=3
  · refine Lane.loss s ⟨line,odd,?_⟩
    intro t b v e;by_cases j:t=3
    · subst t;rw [q _ (by omega),q _ (by omega)]
      exact iff_of_false (by omega) (fun v=>ok.absent v.1)
    exact twin t (by omega) v e
  exact Shift.loss s ⟨line,odd,(q 3 (by omega)).mpr ⟨ok.present,by omega⟩,
    fun v=>ok.absent v.1.1,twin⟩

end
end Screen.DuoPass.FanFifth
