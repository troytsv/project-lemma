import TinyEightRoofExtension
namespace Interval.Eight.Roof
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 120000
variable {a g m n i j k l z x y t r e h s : Nat} {P Q:Board}
def script : Nat := 0x1880b406202d016803405a00d016825405a09501880b406202d016836005a0010188054062015018800c06201f016803405a00d

theorem route : ∀ i:Fin 8,∀ j:Fin 4,cell 3 Extension.code 4 4160
    (plan 4 1 (2+j.val%2+4*(j.val/2)) (2*i.val)) (4*i.val+j.val) ((script >>> (13*(4*i.val+j.val)))%8192)=true :=
  by decide +kernel

theorem special (lo:31≤a) (o:a%2=1) (c:Basic a 3) (front:Front a 8 allPts 0 P)
    (full:∀ z,z<2*a-4→P z) (alive:∀ i,7≤i→i<a-5→P (2*a+i))
    (gone:¬P (2*a-4)) (y3:∀ z,P z→z<3*a ∨ 3*a+1≤z) :
    goodAt a 8 (Regular.mark a 3) P (a+1) ↔
    ¬P (2*a) ∧ ((Jet.digits P (2*a-3) 3=1 ∧ P (3*a-5)) ∨
               (Jet.digits P (2*a-3) 3=3 ∧ ¬P (3*a-5))) := by
  have b:Start a 4 1 P:=⟨lo,.inr rfl,.inl rfl,front,full,alive⟩
  let i:=Jet.digits P (2*a-3) 3
  have il:i<8:=Jet.width _ _ _
  let j:=bit P (2*a)+2*bit P (3*a-5)
  have p:=digit P (2*a)
  have q:=digit P (3*a-5)
  have jl:j<4:=by unfold j;rcases p with p|p <;>rcases q with q|q <;>omega
  have idx:tick a 4 1 P=2*i:=by
    have w:¬P (3*a):=by intro h;have:=y3 _ h;omega
    have e:Jet.digits P (2*a-4) 4=2*i:=by
      dsimp [i];simp only [Jet.digits,Nat.add_zero,bit0 gone]
      rw [show 2*a-4+1=2*a-3 by omega,show 2*a-4+2=2*a-3+1 by omega,
        show 2*a-4+3=2*a-3+2 by omega];omega
    rw [tick,fuel,e,wet,Jet.digits,Jet.digits,Nat.add_zero,bit0 w];omega
  have win:window a 1 P=2+j%2+4*(j/2):=by
    have first:P (3*a-6):=by rw [show 3*a-6=2*a+(a-6) by omega];exact alive _ (by omega) (by omega)
    have z:∀ i,2≤i→i<6→bit P (3*a-6+i)=0:=fun i l r=>bit0
      (fun p=>gone (front.2.2 _ p _ trivial (by unfold D;omega)))
    rw [window,show 3*a-7+1=3*a-6 by omega]
    simp only [Jet.digits,Nat.add_zero,z 2 (by decide) (by decide),z 3 (by decide) (by decide),
      z 4 (by decide) (by decide),z 5 (by decide) (by decide),bit1 first,show 3*a-6+1=3*a-5 by omega]
    unfold j
    rcases p with p|p <;>rcases q with q|q <;>omega
  have s:=b.start
  rw [idx,win] at s
  have r:=route ⟨i,il⟩ ⟨j,jl⟩
  have k:∀ i:Fin 8,∀ j:Fin 4,(4160:Nat).testBit (4*i.val+j.val) ↔
    j.val%2=0 ∧ ((i.val=1 ∧ j.val/2=1) ∨ (i.val=3 ∧ j.val/2=0)):=by decide +kernel
  rw [goodAt,and_iff_right (full _ (by omega)),solve lo o (.inl rfl) c Extension.check r s,k ⟨i,il⟩ ⟨j,jl⟩]
  change j%2=0 ∧ ((i=1 ∧ j/2=1) ∨ (i=3 ∧ j/2=0)) ↔ ¬P (2*a) ∧ ((i=1 ∧ P (3*a-5)) ∨ (i=3 ∧ ¬P (3*a-5)))
  unfold j
  rcases p with ⟨l,t⟩|⟨l,t⟩ <;>rcases q with ⟨d,v⟩|⟨d,v⟩ <;>simp [l,t,d,v]
#print axioms special
end
end Interval.Eight.Roof
