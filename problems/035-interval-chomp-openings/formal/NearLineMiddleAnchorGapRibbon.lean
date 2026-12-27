import NearLineMiddleAnchorGapFinal
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

def Ribbon (P : Board) (l r : Nat) := ∀ i,l≤i → i≤r → pop P l i%2=1 →
  l<i ∧ i<r ∧ P (i-1) ∧ P i

theorem Ribbon.even (d : Ribbon P l r) : pop P l r%2=0 := by
  by_cases u : r<l
  · rw [pop0 (by intros;omega)]
  by_cases e : pop P l r%2=0
  · exact e
  have := (d r (by omega) (by omega) (by omega)).2.1
  omega

theorem Ribbon.empty (d : ∀ z,l≤z → z<r → ¬P z) : Ribbon P l r := by
  intro i b u n
  rw [pop0 (fun z l v=>d z l (by omega))] at n;omega

theorem Ribbon.block (d : pairs P l r) (v : r%2=l%2) : Ribbon P l r := by
  intro i b u n
  obtain ⟨m,y,_,h,j⟩:=arc b u v d n
  exact ⟨m,y,h,j⟩

theorem Ribbon.join (x : Ribbon P l i) (y : Ribbon P i r)
    (b : l≤i) (u : i≤r) : Ribbon P l r := by
  intro j h v n
  by_cases p : j≤i
  · obtain ⟨t,w,d,g⟩:=x _ h p n
    exact ⟨t,by omega,d,g⟩
  rw [Gap.add _ b (by omega)] at n
  have := x.even
  obtain ⟨t,w,d,g⟩:=y j (by omega) v (by omega)
  exact ⟨by omega,w,d,g⟩

theorem Ribbon.byEq (d : Ribbon P l r) (eq : ∀ z,l≤z → z<r → (Q z ↔ P z)) : Ribbon Q l r := by
  intro j h v n
  rw [popEq (Q:=P) (fun z l u=>eq z l (by omega))] at n
  obtain ⟨t,w,g,p⟩:=d _ h v n
  exact ⟨t,w,(eq _ (by omega) (by omega)).mpr g,(eq _ h w).mpr p⟩

theorem Ribbon.keep (d : Ribbon P l r) (u : i≤r) (even : pop P l i%2=0) : Ribbon P l i := by
  intro j h v n
  obtain ⟨t,w,g,p⟩:=d _ h (by omega) n
  have ne : j≠i := by rintro rfl;omega
  exact ⟨t,by omega,g,p⟩

def Dart (a c w : Nat) (P : Board) := ∃ j,1<j ∧ j<k a c ∧ P (2*a+j) ∧
    ∀ Q : Board, (∀ z, 2*a+1≤z → z<2*a+k a c → (Q z ↔ P z ∧ z≠2*a+j)) →
    Ribbon Q (2*a+1) (2*a+k a c) ∧ (w=2 ∨ ¬Q (2*a+w) ∨ ¬Q (2*a+(w-1)))

theorem Dart.copy (d : Dart a c w P) (u : ∀ z, 2*a≤z → z<2*a+k a c → (Q z ↔ P z)) :
    Dart a c w Q := by
  obtain ⟨j,v,b,p,f⟩:=d
  exact ⟨j,v,b,(u _ (by omega) (by omega)).mpr p,fun R g=>f _ (fun z l v=>by rw [g _ l v,u _ (by omega) v])⟩

end
end NearPass.Anchor.Gap
