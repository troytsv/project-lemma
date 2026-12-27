import FanFifthJump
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

theorem Wave.pair (s : Bounds a c k m) (p : Wave a c k m P) (v:P (3*a+i)) (l:5≤i) (u₀:i<u) (h:u≤m-2)
    (firstY:∀ z, 5≤z → z<u → ¬cut a c P (3*a+i) (4*a+k+z))
    (d:¬(i+1=u ∧ i%2=1))
    (e:pop (cut a c P (3*a+i)) (4*a+k+5) (4*a+k+(m-2)+1)%2=1) :
    ∃ y,cut a c P (3*a+i) y ∧ Wave a c k m (Interval.duo a c P (3*a+i) y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e
  obtain ⟨j,l₁,u₁,f,t⟩ : ∃ j, 5≤j ∧ j<u ∧ P (3*a+j) ∧
      (j=i+1 ∧ i%2=1 ∨ i=j+1 ∧ j%2=1) := by
    by_cases o:i%2=1
    · exact ⟨i+1,by omega,by omega,(p.twin i l (by omega) o).mp v,by omega⟩
    exact ⟨i-1,by omega,by omega,(p.twin (i-1) (by omega) (by omega) (by omega)).mpr (by
      rw [show i-1+1=i by omega];exact v),by omega⟩
  let R:=Interval.duo a c P (3*a+i) (3*a+j)
  have z (x) (h:x≤4*a) : R x ↔ P x ∧ x≠3*a+i ∧ x≠3*a+j:=by
    unfold R Interval.duo cut D;rw [and_assoc];apply and_congr_right;intro _;omega
  refine ⟨3*a+j,⟨f,by unfold D;omega⟩,show Wave a c k m R from
    ⟨⟨(z _ (by omega)).mpr ⟨p.b,by omega⟩,fun v=>p.e v.1.1,?_,
      fun _ b h=>(z _ (by omega)).mpr ⟨p.high _ b h,by omega⟩⟩,
    kept s.toSize p.f (by omega) (by omega),fun _ w=>p.tail _ w.1.1,
    (z _ (by omega)).mpr ⟨p.a0,by omega⟩,(z _ (by omega)).mpr ⟨p.q0,by omega⟩,
    fun v=>p.q1 v.1.1,(z _ (by omega)).mpr ⟨p.q2,by omega⟩,
    fun _ b h=>(z _ (by omega)).mpr ⟨p.qh _ b h,by omega⟩,
    fun _ b h=>(z _ (by omega)).mpr ⟨p.h _ b h,by omega⟩,fun _ b h v=>p.hm _ b h v.1.1,
    fun _ b h=>(z _ (by omega)).mpr ⟨p.center _ b h,by omega⟩,?_⟩⟩
  · intro x b g w;rw [z _ (by omega),z _ (by omega),p.twin _ b g w]
    apply and_congr_right;intro _;omega
  rw [popEq (Q:=cut a c P (3*a+i))];exact e
  intro y b g;refine ⟨fun v=>v.1,fun v=>⟨v,?_⟩⟩
  obtain ⟨y,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a+k≤y)
  have :=Nat.le_of_not_gt (fun t=>firstY _ (by omega:y≥5) t v)
  unfold D;omega

theorem Wave.low (s : Bounds a c k m) (p : Wave a c k m P) (_v:P x) (h:x≤3*a)
    (l:5≤u) (b:u≤m-2) (pt:cut a c P x (4*a+k+u)) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  by_cases w:x=3*a
  · subst x
    have g:Room a c (3*a+1) P:=by
      refine ⟨p.f.toReady,?_⟩
      intro z l h;by_cases y:z=3*a
      · rw [y];exact p.q0
      exact p.f.haveAt _ l (by omega)
    exact (CoastPass.zero s.toSize s.e g (by omega)).reject
  have d:=pt.2;unfold D at d
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:2*a+k≤x)
  rw [Nat.add_assoc (2*a) k]
  by_cases e:j=m
  · subst j;exact ((p.south s pt.1 (by omega)).flip (by unfold D;omega)).reject
  let o:=decide (pop P (3*a+2) (3*a+(m-3)+1)%2=1)
  exact (northN s p.f p.q0 p.q1 (by omega) (by omega:j<m)
    (GapPass.covered s p.f pt.1 (by omega) (by omega))
    (fun _ b h=>GapPass.covered s p.f pt.1 (by omega) (by omega)) o (by
      unfold o;by_cases v:pop P (3*a+2) (3*a+(m-3)+1)%2=1 <;> simp [v] <;> omega)).reject

end
end Screen.DuoPass.FanFifth
