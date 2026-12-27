import EightQuietVMap
namespace Interval.Eight.Little
open Cube
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000
variable {a g w t j d y i n v u h s x e r b : Nat} {P Q:Board}

structure State (a v u e n:Nat) (P:Board) : Prop where
  lo : 31≤a
  front : Front a 8 allPts 0 P
  full : ∀ x,x<a→P x
  cap : ∀ z,P z→z<2*a+5
  veq : v=Jet.digits P (2*a) 5
  ueq : u=Jet.digits P a (width v)
  eeq : e=pop P (a+width v) (2*a-7)
  neq : n=Jet.digits P (2*a-7) 7

theorem State.vsize (b:State a v u e n P) : v<32 := by rw [b.veq];exact Jet.width _ _ _
theorem State.nsize (b:State a v u e n P) : n<128 := by rw [b.neq];exact Jet.width _ _ _
theorem State.usize (b:State a v u e n P) : u<2^width v := by rw [b.ueq];exact Jet.width _ _ _
theorem State.vbit (b:State a v u e n P) (l:i<5) : v.testBit i ↔ P (2*a+i) := by
  rw [b.veq];exact Jet.digBit _ _ l
theorem State.ubit (b:State a v u e n P) (l:i<width v) : u.testBit i ↔ P (a+i) := by
  rw [b.ueq];exact Jet.digBit _ _ l
theorem State.nbit (b:State a v u e n P) (l:i<7) : n.testBit i ↔ P (2*a-7+i) := by
  rw [b.neq];exact Jet.digBit _ _ l

theorem bounded : ∀ v:Fin 32, width v.val≤12 ∧ v.val<2^(run v.val) ∧
    (v.val=0 ∨ (0<run v.val ∧ v.val.testBit (run v.val-1))) := by decide +kernel
theorem State.limits (b:State a v u e n P) : 7≤width v ∧ width v≤12 :=
  ⟨by unfold width;omega,(bounded ⟨v,b.vsize⟩).1⟩
theorem State.high (b:State a v u e n P) (p:P (2*a+i)) : i<run v := by
  have q:=(b.vbit (show i<5 by have:=b.cap _ p;omega)).mpr p
  apply Classical.byContradiction;intro h
  have z:=Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bounded ⟨v,b.vsize⟩).2.1
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))
  change v.testBit i=false at z
  rw [z] at q;contradiction

theorem State.top (b:State a v u e n P) (pos:0<v) :
    0<run v ∧ P (2*a+(run v-1)) := by
  have h:=b.limits;unfold width at h
  have k:0<run v ∧ v.testBit (run v-1):=(bounded ⟨v,b.vsize⟩).2.2.resolve_left (by exact Nat.ne_of_gt pos)
  exact ⟨k.1,(b.vbit (by omega)).mp k.2⟩

theorem State.low (b:State a v u e n P) : u%2^run v=2^run v-1 := by
  have lo:=b.lo
  have h:=b.limits;unfold width at h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one]
  by_cases z:i<run v
  · have p:0<v:=by apply Classical.byContradiction;intro q;rw [show v=0 by omega] at z;unfold run at z;simp at z
    have t:=b.front.2.2 _ (b.top p).2 (a+i) trivial (by unfold D;omega)
    simp [z,(b.ubit (i:=i) (by unfold width;omega)).mpr t]
  simp [z]

theorem State.count (b:State a v u e n P) : Chain.stock a P=span u v+e := by
  have lo:=b.lo;have l:=b.limits
  rw [Chain.stock,Rim.popAdd _ (by omega:a+6≤a+width v) (by omega),←b.eeq,span]
  congr 1
  rw [show a+width v=a+6+(width v-6) by omega]
  symm;apply Rear.tracks
  intro j h;rw [b.ubit (by omega),Nat.add_assoc]

def clip (a:Nat) (P:Board) : Board := fun z=>P z ∧ z<2*a

theorem State.row (b:State a v u e n P) : Tower.Row a (clip a P) (address u n) := by
  have lo:=b.lo;have l:=b.limits
  refine ⟨⟨fun _ _=>trivial,fun _ h=>by omega,?_⟩,
    fun i h=>⟨b.full _ (by omega),by omega⟩,fun i h=>h.2,size b.nsize _,?_⟩
  · rintro y ⟨p,t⟩ z _ q
    exact ⟨b.front.2.2 _ p _ trivial q,by unfold D at q;omega⟩
  intro i hi
  rw [Little.row b.nsize,Tower.pt,clip]
  by_cases j:i<7
  · rw [ite_eq_left j,ite_eq_left (by omega)]
    exact iff_of_true rfl ⟨b.full _ (by omega),by omega⟩
  rw [ite_eq_right j]
  by_cases d:i<13
  · rw [ite_eq_left d,ite_eq_left d,b.ubit (by omega),show a-7+i=a+(i-7) by omega,
      and_iff_left (by omega)]
  rw [ite_eq_right d,ite_eq_right d,b.nbit (by omega),and_iff_left (by omega)]

theorem State.shape (b:State a v u e n P) :
    ∃ s,Tower.Shape a (clip a P) s ∧ normal s=label u (span u v+e) := by
  have lo:=b.lo;have h:=b.limits
  obtain ⟨t,f⟩:=Chain.first a (clip a P)
  refine ⟨_,⟨_,f,rfl⟩,?_⟩
  have z:Chain.stock a (clip a P)=Chain.stock a P:=by
    apply popEq;intro i _ d;exact and_iff_left (by omega)
  rw [z,←b.count]
  rcases f with q|⟨l,r,p,m⟩
  · rw [z] at q;rw [q];rfl
  have u6 : u.testBit 6 = true ↔ t-a=6 := by
    rw [b.ubit (by omega)]
    constructor
    · intro w
      by_cases k:a+6<t
      · exact (m (a+6) (by omega) k ⟨w,by omega⟩).elim
      omega
    intro w;rw [show a+6=t by omega];exact p.1
  unfold normal Tower.kind label
  simp only [u6]
  repeat' first|omega|split

end
end Interval.Eight.Little
