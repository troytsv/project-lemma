import TinyEightRoofSpec
namespace Interval.Eight.Roof
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 120000
variable {a g m n i j k l z x y t b r e h s : Nat} {P Q:Board}

theorem hit (l:i<r) :
    (m/2^j%2^r).testBit i ↔ m.testBit (i+j) := by
  simp [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,l]

theorem View.lowBits (lo:31≤a) (s:View a P m) (l:i<12) :
    (u m).testBit i ↔ P (a+i) := by
  have p:=(Roof.hit (m:=m) (j:=7) l).trans (s.read (i+7) (by omega))
  rw [slot,ite_eq_left (by omega),show a-7+(i+7)=a+i by omega] at p
  exact p

theorem View.lowWord (lo:31≤a) (s:View a P m) : Jet.digits P a 12=u m := by
  apply Nat.eq_of_testBit_eq;intro i
  by_cases l:i<12
  · exact Bool.eq_iff_iff.mpr ((Jet.digBit _ _ l).trans (s.lowBits lo l).symm)
  have b:u m<2^12:=Nat.mod_lt _ (by decide)
  have e:=Nat.pow_le_pow_right (by decide:0<2) (by omega:12≤i)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Jet.width _ _ _) e),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b e)]

theorem View.highWord (s:View a P m) : Jet.digits P (2*a-7) 7=nHi m := by
  apply Nat.eq_of_testBit_eq;intro i
  by_cases l:i<7
  · have p:=(Roof.hit (m:=m) (j:=19) l).trans (s.read (i+19) (by omega))
    rw [slot,ite_eq_right (by omega),ite_eq_left (by omega),show i+19-19=i by omega] at p
    exact Bool.eq_iff_iff.mpr ((Jet.digBit _ _ l).trans p.symm)
  have b:nHi m<2^7:=Nat.mod_lt _ (by decide)
  have e:=Nat.pow_le_pow_right (by decide:0<2) (by omega:7≤i)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Jet.width _ _ _) e),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b e)]

theorem View.vWord (lo:31≤a) (s:View a P m) : Jet.digits P (2*a) 5=v m := by
  apply Nat.eq_of_testBit_eq;intro i
  by_cases l:i<5
  · have p:=(Roof.hit (m:=m) (j:=26) l).trans (s.read (i+26) (by omega))
    rw [slot,ite_eq_right (by omega),ite_eq_left (by omega),show 2*a-7+(i+26-19)=2*a+i by omega] at p
    exact Bool.eq_iff_iff.mpr ((Jet.digBit _ _ l).trans p.symm)
  have b:v m<2^5:=Nat.mod_lt _ (by decide)
  have e:=Nat.pow_le_pow_right (by decide:0<2) (by omega:5≤i)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Jet.width _ _ _) e),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b e)]

theorem View.highCap (lo:31≤a) (s:View a P m) (low:m<2^31) : ∀ x,P x → x<2*a+5 := by
  intro x p
  rcases s.cap _ p with l|⟨l,h⟩
  · exact l
  let i:=31+(x-(3*a-6))
  have t: m.testBit i:=(s.read i (by unfold i;omega)).mpr (by
    rw [slot,ite_eq_right (by unfold i;omega),ite_eq_right (by unfold i;omega),
      show 3*a-6+(i-31)=x by unfold i;omega];exact p)
  have:=Nat.pow_le_pow_right (by decide:0<2) (by unfold i;omega:31≤i)
  have:=Nat.ge_two_pow_of_testBit t
  omega

theorem View.done (lo:31≤a) (s:View a P m) (low:m<2^31) (zero:v m=0) : ∀ x,P x → x<2*a := by
  intro x p
  by_cases h:x<2*a
  · exact h
  have :=s.highCap lo low _ p
  have t:=(Jet.digBit P (2*a) (by omega:x-2*a<5)).mpr (by rwa [show 2*a+(x-2*a)=x by omega])
  rw [s.vWord lo,zero,Nat.zero_testBit] at t
  contradiction

theorem View.all (lo:31≤a) (s:View a P m) (live:v m≠0) :
    ∀ x,x<a → P x := by
  obtain ⟨j,l,p⟩:∃ j,j<5 ∧ P (2*a+j):=by
    apply Classical.byContradiction
    intro no
    have h:∀ j,j<5→¬P (2*a+j):=fun j l p=>no ⟨j,l,p⟩
    apply live
    rw [←s.vWord lo]
    apply Nat.eq_of_testBit_eq;intro j
    rw [Nat.zero_testBit]
    by_cases u:j<5
    · exact Bool.eq_false_iff.mpr (fun t=>h j u ((Jet.digBit _ _ u).mp t))
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Jet.width _ _ _) (Nat.pow_le_pow_right (by decide) (by omega)))
  intro x u
  by_cases r:x<a-7
  · exact s.full _ r
  exact s.front.2.2 _ p _ trivial (by unfold D;omega)

theorem View.topDigits (s:View a P m) : Jet.digits P (a-7) 13=m%8192 := by
  apply Nat.eq_of_testBit_eq;intro j
  by_cases u:j<13
  · have p:=s.read j (by omega)
    rw [slot,ite_eq_left (by omega)] at p
    rw [show 8192=2^13 by decide,Nat.testBit_mod_two_pow,decide_eq_true u,Bool.true_and]
    exact Bool.eq_iff_iff.mpr ((Jet.digBit _ _ u).trans p.symm)
  have t:=Nat.pow_le_pow_right (by decide:0<2) (by omega:13≤j)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Jet.width _ _ _) t),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide:0<8192)) t)]

theorem View.tower (lo:31≤a) (s:View a P m) (low:m<2^31) (zero:v m=0) :
    Tower.Row a P (base m) := by
  have r:=Tower.rowRead lo s.front s.full (s.done lo low zero)
  rw [Tower.word,s.topDigits,s.highWord] at r;exact r

def shrink (a:Nat) (P:Board) : Board := fun x=>P x ∧ x<2*a+5
theorem View.shrink (lo:31≤a) (s:View a P m) : View a (Roof.shrink a P) (m%2^31) := by
  refine ⟨⟨fun _ _=>trivial,fun _ h _=>by omega,?_⟩,fun j p=>.inl p.2,
    fun j l=>⟨s.full _ l,by omega⟩,Nat.lt_of_le_of_lt (Nat.mod_le ..) s.size,?_⟩
  · rintro y ⟨p,u⟩ x _ d
    exact ⟨s.front.2.2 _ p _ trivial d,by unfold D at d;omega⟩
  intro j l
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,s.read _ l,Roof.shrink,and_comm]
  apply and_congr_right;intro _;unfold slot;repeat' first|omega|split

end
end Interval.Eight.Roof
