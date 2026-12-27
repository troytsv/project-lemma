import NearLineMiddleFringeFlexFlame
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Anchor.Reserve Switch
namespace Flex

theorem Arc.guard (s:Size a c) (f:Arc a c r u P) (o:r%2=1)
    (n:Next a r P w) (e:w%2=1)
    (b:a+k a c<z) (d:z<2*a-2) : won a c (cut a c P z):=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.top
  let Q:=duo a c P z (a+k a c)
  have eq:∀ i,i<a+k a c → (Q i ↔ P i):=fun i j=>duoSame (by omega) (by omega) (by omega) (by omega)
  have C:∀ i,2*a≤i → i<2*a+k a c → (Q i ↔ i<2*a+r):=by
    intro i b d
    rw [←f.row _ b d];exact duoSame (by omega) (by omega) (by omega) (by omega)
  have roof:∀ i,Q i → i<2*a+r:=by
    intro i p
    have :=f.roof _ p.1.1;have h:=p.2;unfold D at h
    by_cases u:i<2*a
    · omega
    exact (C _ (by omega) (by omega)).mp p
  have p:=f.full z (by omega) (by omega)
  have q:=f.full (a+k a c) (by omega) (by omega)
  have eb:above a Q+2=above a P:=duoCount p q (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) c
  have low:U a Q (c-2)=U a P (c-2):=popEq (fun _ _ _=>eq _ (by omega))
  have ts:T a Q a=r:=by
    unfold T;rw [Gap.add _ (j:=2*a+r) (by omega) (by omega),
      popfull (r:=2*a+r) (fun i j h=>(C _ j (by omega)).mpr h),
      pop0 (l:=2*a+r) (fun i b d p=>by have :=roof i p;omega)];omega
  have :=f.count s
  apply Hall.done (survives q (by omega) (by omega))
  apply (Table.prot s).odd (P:=Q) (r:=r) (duoFrame f.toFrame (by omega) (by omega))
    (fun i p=>by have :=roof i p;omega) (by omega) (by omega) o
    (fun i h=>(C _ (by omega) (by omega)).mpr (by omega)) (fun p=>by have :=roof _ p;omega)
    (by omega) (by omega) (by omega)
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.full _ (by omega) (by omega)))
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.full _ (by omega) (by omega)))
  intro i j h p m
  have :=n.1
  by_cases v:i<w
  · exact False.elim (n.2.2 i j v p.1.1)
  by_cases g:w<i
  · exact False.elim (m w n.1 g ((eq _ (by omega)).mpr n.2.1))
  omega

theorem Arc.oddUpper (s:Size a c) (f:Arc a c r u P) (o:r%2=1)
    (l:a+(c-2)≤z) (d:z<2*a) (p:P z) : won a c (cut a c P z):=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.top
  by_cases ev:F a c (cut a c P z)%2=0
  · have h:=(f.oddHigh s (Table.double s) o l d p ev).1
    exact done h.1 h.2
  by_cases pen:z=2*a-2
  · subst z;exact f.pen s o
  by_cases last:z=2*a-1
  · apply False.elim;apply ev
    unfold F;rw [popEq (Q:=P) (fun i j h=>by
      refine ⟨And.left,fun p=>survives p (by omega) ?_⟩
      have :=f.far _ j h p;omega)]
    exact f.even
  have b:a+k a c<z:=by
    apply Classical.byContradiction;intro n
    rw [f.middle s l (by omega)] at ev;omega
  obtain ⟨w,n,v⟩:=f.next s
  by_cases e:w%2=1
  · exact f.guard s o n e b (by omega)
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show a+k a c≤z by omega)
  exact f.flame s o n v (by omega) (t:=t) (by omega) (by omega)

end Flex
end
end NearPass.Index
