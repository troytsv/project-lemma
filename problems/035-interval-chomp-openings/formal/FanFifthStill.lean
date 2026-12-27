import FanFifthTrick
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

theorem Pool.low (s : Bounds a c k m) (p : Pool a c k m P) (v:P x) (h:x<3*a)
    (l:5≤u) (b:u≤m-2) (pt:cut a c P x (4*a+k+u)) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have d:=pt.2;unfold D at d
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:2*a+k≤x)
  rw [Nat.add_assoc (2*a) k] at v ⊢
  by_cases e:j=m
  · subst j;exact (p.wipe s v (.inl rfl) (by omega)).reject
  by_cases n:P (2*a+(k+m))
  · exact p.flow s n pt.1 l b (by omega) (by omega)
  by_cases g:j<m-1
  · exact (p.trickle s n (by omega) g).reject
  rw [show j=m-1 by omega]
  exact (p.tide s n (p.cover s pt.1 (by omega) (by omega))).reject

theorem Pool.under (s : Bounds a c k m) (p : Pool a c k m P) (v:P x) (h:3*a≤x) (t:x≤4*a)
    (l:5≤u) (b:u≤m-2) (pt:cut a c P x (4*a+k+u)) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have d:=pt.2;unfold D at d
  by_cases w:x=3*a ∨ x=3*a+2
  · by_cases n:P (2*a+(k+m))
    · rcases w with rfl|rfl
      · have g:Room a c (3*a+1) P:=by
          refine ⟨p.f,?_⟩
          intro z l h;by_cases y:z=3*a
          · rw [y];exact p.q0
          exact (p.room s n).haveAt _ l (by omega)
        exact (CoastPass.zero s.toSize s.e g (by omega)).reject
      exact (p.wipe s v (.inr (by unfold ample;omega)) (fun _=>n)).reject
    exact (p.trick s n v w).reject
  have y:x≠3*a+1:=fun z=>by subst x;exact p.q1 v
  have t₀:x<3*a+k+m-1:=by
    by_cases z:x=4*a
    · subst x;exact False.elim (p.a0 v)
    apply Nat.lt_of_not_ge;intro f
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a+k≤x)
    rw [Nat.add_assoc] at v;exact p.hm i (by omega) (by omega) v
  exact (p.wipe s v (.inr (by unfold ample;omega)) (by omega)).reject

theorem Pool.next (s : Bounds a c k m) (p : Pool a c k m P) (v:P x) (h:4*a<x) :
    ∃ y, cut a c P x y ∧ Pool a c k m (Interval.duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  obtain ⟨l,t⟩:=(p.tail _ v).resolve_left (by omega)
  obtain ⟨y,a₁,a₂,q,d⟩:=popOther l (by omega) v p.calmY
  have b:cut a c P x y:=⟨q,by unfold D;omega⟩
  let R:=Interval.duo a c P x y
  have z (i) (g:i≤4*a) : R i ↔ P i:=
    ⟨fun w=>w.1.1,fun w=>⟨⟨w,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine ⟨y,b,show Pool a c k m R from ⟨⟨(p.f.keep s.toSize (by omega)).keep s.toSize (by omega),
    fun _ w=>(z _ (by omega)).mpr (p.d _ w),fun _ w=>p.tail _ w.1.1,fun w=>p.a0 w.1.1,
    (z _ (by omega)).mpr p.q0,fun w=>p.q1 w.1.1,fun _=>(z _ (by omega)).mpr p.two,
    fun _ b h=>(z _ (by omega)).mpr (p.qh _ b h),fun _ b h=>(z _ (by omega)).mpr (p.h _ b h),
    fun _ b h w=>p.hm _ b h w.1.1⟩,(z _ (by omega)).mpr p.two,fun _ b h=>(z _ (by omega)).mpr (p.center _ b h),
    ?_,?_,?_⟩⟩
  · rw [meterEq (a:=a) (k:=k) (P:=R) (Q:=P) m (fun _ _=>z _ (by omega)),p.ev]
    unfold faint;rw [show ink R (2*a+(k+m))=ink P (2*a+(k+m)) by
      apply Bool.eq_iff_iff.mpr;rw [onB,onB,z _ (by omega)]]
  · intro n;have g:=p.strong (fun v=>n ((z _ (by omega)).mpr v))
    refine ⟨(z _ (by omega)).mpr g.b,fun v=>g.e v.1.1,?_,fun _ b h=>(z _ (by omega)).mpr (g.high _ b h)⟩
    intro j b h e;rw [z _ (by omega),z _ (by omega),g.twin j b h e]
  have r:=removeTwo v b l (by omega) a₁ a₂ (by omega)
  have :=p.calmY;unfold R;omega

end
end Screen.DuoPass.FanFifth
