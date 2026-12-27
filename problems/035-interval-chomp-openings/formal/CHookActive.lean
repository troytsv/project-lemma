import CHookScan
import CHookCut
namespace Current.Hook
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}
open Watch Bell

theorem activeApp {l m} : active (l++m) z ↔ active l z ∨ active m z := by
  constructor
  · rintro ⟨t,h,u,v⟩
    rcases List.mem_append.mp h with r|r
    · exact .inl ⟨t,r,u,v⟩
    exact .inr ⟨t,r,u,v⟩
  rintro (⟨t,h,u,v⟩|⟨t,h,u,v⟩)
  · exact ⟨t,List.mem_append.mpr (.inl h),u,v⟩
  exact ⟨t,List.mem_append.mpr (.inr h),u,v⟩

theorem activeFork {l} : active (⟨v,branch,x⟩::l) z ↔ active l z := by
  constructor
  · rintro ⟨t,h,u,e⟩
    rcases List.mem_cons.mp h with rfl|r
    · contradiction
    exact ⟨t,r,u,e⟩
  rintro ⟨t,h,u,e⟩;exact ⟨t,List.mem_cons.mpr (.inr h),u,e⟩

theorem activeCol {t₀ t₁ t₂ t₃} :
    active (col a p i t₀ t₁ t₂ t₃) z ↔
      z=i ∨ z=a+i ∨ z=2*a+i ∨ z=p+4+i := by
  simp [active,col,tagX,tagW,tagE,tagR]

def tailSites (a p i z : Nat) :=
  (i≤z ∧ z<p) ∨ (p+4+i≤z ∧ z<2*p+4) ∨ (a+i≤z ∧ z<a+p) ∨
  (2*a+i≤z ∧ z+1<2*a+p) ∨ z=2*a+p ∨ z=2*a+p+1

theorem activeRest (q : i+2*n+1=p) :
    active (rest a p i n) z ↔ tailSites a p i z := by
  induction n generalizing i with
  | zero =>
    rw [rest,activeFork]
    simp [tail,active,tagX,tagW,tagR,tagI,tagJ,tailSites]; omega
  | succ n ih =>
    rw [rest,activeFork,activeApp,ih (i:=i+2) (by omega)]
    have b : active (block a p i) z ↔
        (z=i ∨ z=a+i ∨ z=2*a+i ∨ z=p+4+i) ∨
        (z=i+1 ∨ z=a+(i+1) ∨ z=2*a+(i+1) ∨ z=p+4+(i+1)) := by
      unfold block
      split <;> try split
      all_goals simp only [activeApp,activeCol]
    rw [b];unfold tailSites;omega

theorem activeWord (q : p=4+2*n) (wide : 4*p+14≤a) : active (word a p n) z ↔ compact a p z := by
  have r : active (init a p) z ↔
      z=2*p+4 ∨ z=2*p+5 ∨ z=p ∨ z=p+1 ∨ z=a+p ∨ z=a+p+1 ∨
      z=a-3 ∨ z=a-3+1 ∨ z=a-3+2 ∨ z=2*a-1 ∨ z=p+3 := by
    simp [init,active,tagQ,tagS,tagO,tagD,tagH,tagK,tagW,tagE,tagR]
  simp only [word,first,activeApp,activeCol,activeRest (i:=3) (n:=n) (p:=p) (by omega),r]
  unfold tailSites compact;omega
#print axioms activeWord

end
end Current.Hook
