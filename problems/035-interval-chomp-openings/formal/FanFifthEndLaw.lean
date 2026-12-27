import FanFifthEndCover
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

theorem CurrentRow.next (s : Bounds a c k m) (p : CurrentRow a c k m P)
    (l : 4*a+1<x) (u : x<4*a+k+2) (q : P x) :
    ∃ y,cut a c P x y ∧ CurrentRow a c k m (Interval.duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have neq:x≠4*a+2:=by rintro rfl;exact p.two q
  have step : ∃ y,P y ∧ x≠y ∧ 4*a+2<y ∧ y<4*a+k+2 ∧
      (4*a+m<x ∧ 4*a+m<y ∨ ∃ i,3≤i ∧ i<m ∧ i%2=1 ∧
        (4*a+i=x ∧ 4*a+(i+1)=y ∨ 4*a+i=y ∧ 4*a+(i+1)=x)) := by
    by_cases d:4*a+m<x
    · obtain ⟨y,l,u,g,e⟩:=popOther (by omega : 4*a+m+1≤x) u q p.mid
      exact ⟨y,g,e.symm,by omega,u,.inl ⟨d,by omega⟩⟩
    obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤x)
    by_cases h:z%2=1
    · exact ⟨4*a+(z+1),(p.twin z (by omega) (by omega) h).mp q,by omega,by omega,by omega,
        .inr ⟨z,by omega,by omega,h,.inl ⟨rfl,rfl⟩⟩⟩
    have b:=p.twin (z-1) (by omega) (by omega) (by omega)
    rw [show z-1+1=z by omega] at b
    exact ⟨4*a+(z-1),b.mpr q,by omega,by omega,by omega,
      .inr ⟨z-1,by omega,by omega,by omega,.inr ⟨rfl,by omega⟩⟩⟩
  obtain ⟨y,r,d,l',u',t⟩:=step
  obtain ⟨g,h,w⟩:=Narrow.upperPair (a:=a) (by omega) (by omega) (by omega) (by omega) q r d c
  refine ⟨y,⟨r,by unfold D;omega⟩,kept s.toSize p.f (by omega) (by omega),
    fun z l=>(g _ (by omega)).trans (p.q _ l),(h _ (by omega)).mpr ⟨p.tip,by omega⟩,
    fun r=>p.two r.1.1,?_,?_,?_⟩
  · intro z b e o
    rw [h _ (by omega),h _ (by omega),p.twin _ b e o]
    apply and_congr_right;intro
    rcases t with a'|⟨i,a,b,d,v⟩ <;> omega
  · rcases t with a'|⟨i,a,b,d,v⟩
    · have e:=w (4*a+m+1) (4*a+k+2) (by omega) u (by omega) u' (by omega)
      have :=p.mid;omega
    rw [popEq (Q:=P) (by intro z e f;rw [h _ (by omega),and_iff_left (by omega)])]
    exact p.mid
  intro z l;rw [duo_eq,p.cap _ l]
  apply and_iff_left_of_imp
  intro b;unfold Gone D;omega

theorem CurrentRow.loss (s : Bounds a c k m) (p : CurrentRow a c k m P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind t ih =>
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,q,r⟩
    by_cases low:x≤4*a
    · exact p.small s q low ⟨q,r⟩
    by_cases big:4*a+k+2≤x
    · exact ((p.one s q big).flip (by unfold D;omega)).reject ⟨q,r⟩
    by_cases x1:x=4*a+1
    · subst x;exact ((p.twoX s).flip (by unfold D;omega)).reject ⟨q,r⟩
    obtain ⟨y,d,h⟩:=p.next s (by omega) (by omega) q
    have dec:=size_down (Q:=Interval.duo a c P x y) (fun _ p=>p.1.1) q
      (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    exact (recursion.mp r).2 ⟨y,d,ih _ (n ▸ dec) h rfl⟩

theorem completed (s : Bounds a c k m) : EndLaw a c k m := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  intro d P b f q t
  refine CurrentRow.loss s ⟨f,?_,(t 1).mpr (by omega),by rw [t];omega,?_,?_,?_⟩
  · intro z u
    by_cases e:z=a
    · subst z;rw [show 3*a+a=4*a+0 by omega,t];omega
    exact q _ (by omega)
  · intro z l u e;rw [t,t];omega
  · rw [popfull]
    · omega
    intro z l u;obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤z)
    rw [t];omega
  intro z l;obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤z)
  rw [t];omega

open Layers
theorem joined (s : Params a c r m) (h : 10≤m) (w : 3*m≤r)
    (f : Outer a c m) (g : Inner a c m) :
    ∀ u v, joints m u v → ∀ x, 4*a-m≤x → x≤4*a →
      ¬Loss a c off (clip (5*a) (cut a c (upon a c (strand a m u v)) x)) :=
  exits s h w f g (splitDone (Coast.bounds s h w)) (completed (Coast.bounds s h w))
#print axioms CurrentRow.loss
#print axioms completed
#print axioms joined
end
end Screen.DuoPass.FanFifth
