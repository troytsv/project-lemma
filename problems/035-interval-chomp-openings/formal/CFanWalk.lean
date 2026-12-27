import CFanScan
import CFanWire
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

variable {l m : List Tile}

structure LastScan (a p i : Nat) (l : List Tile) : Prop where
  order : List.Pairwise (connected (D a (p+4))) l
  rank : ∀ t∈l, t.d.site=true → ∃ r, Spot a p r t ∧ 5*i≤r
  reads : ∀ s x, i≤s → s<p+3 → sites a p s x → active l x
  endPt : active l p

theorem LastScan.prefix (lo : 4≤p) (wide : 4*p+14≤a) (le : i≤j)
    (r : Scan a p i j l) (v : LastScan a p j m) : LastScan a p i (l++m) := by
  constructor
  · refine List.pairwise_append.mpr ⟨r.order,v.order,?_⟩
    intro s hs t ht su tu
    obtain ⟨_,c,_,z⟩ := r.rank s hs su
    obtain ⟨_,d,b⟩ := v.rank t ht tu
    exact sorted lo wide c d (by omega) su tu
  · intro t e ts
    rcases List.mem_append.mp e with f | f
    · obtain ⟨n,s,h,_⟩ := r.rank t f ts
      exact ⟨n,s,h⟩
    obtain ⟨n,s,_⟩ := v.rank t f ts
    exact ⟨n,s,by omega⟩
  · intro s x ls rs e
    by_cases c : s<j
    · obtain ⟨t,h,u,d⟩ := r.reads _ _ ls c e
      exact ⟨t,List.mem_append.mpr (.inl h),u,d⟩
    obtain ⟨t,h,u,d⟩ := v.reads _ _ (by omega) rs e
    exact ⟨t,List.mem_append.mpr (.inr h),u,d⟩
  obtain ⟨t,h,u,d⟩ := v.endPt
  exact ⟨t,List.mem_append.mpr (.inr h),u,d⟩

theorem scanFirst (lo : 4≤p) (wide : 4*p+14≤a) : Scan a p 0 7 (first a p) := by
  unfold first
  refine Scan.append (j:=6) lo wide (by omega) ?_ (scanCol (i:=3) lo wide (by omega))
  refine Scan.append (j:=5) lo wide (by omega) ?_ (scanCol (i:=2) lo wide (by omega))
  refine Scan.append (j:=4) lo wide (by omega) ?_ (scanCol (i:=1) lo wide (by omega))
  refine Scan.append (j:=3) lo wide (by omega) ?_ (scanCol (i:=0) lo wide (by omega))
  refine Scan.append (j:=2) lo wide (by omega) ?_ (scanNeg (i:=2) lo wide (by omega))
  refine Scan.append (j:=1) lo wide (by omega) ?_ (scanNeg (i:=1) lo wide (by omega))
  exact scanNeg lo wide (by decide)

theorem scanBlock (lo : 4≤p) (wide : 4*p+14≤a) (h : i+2≤p) :
    Scan a p (i+3) (i+5) (block a p i) := by
  unfold block
  repeat' first | split |
      exact Scan.append (j:=i+4) lo wide (by omega)
        (scanCol (i:=i) lo wide (by omega)) (scanCol (i:=i+1) lo wide (by omega))

theorem scanRest (lo : 4≤p) (wide : 4*p+14≤a) (h : p=i+2*n) :
    LastScan a p (i+3) (rest a p i n) := by
  induction n generalizing i with
  | zero =>
    constructor
    · simp [rest,List.pairwise_cons,connected,branch]
    · intro t e s
      simp [rest] at e
      rcases e with rfl|rfl
      · contradiction
      exact ⟨_,.O,by omega⟩
    · intro s x v u; omega
    exact ⟨⟨A73,tagO,p⟩,by simp [rest],rfl,rfl⟩
  | succ n ih =>
    rw [rest,←List.cons_append]
    exact LastScan.prefix (j:=i+5) lo wide (by omega)
      (scanBlock lo wide (by omega)).skip (ih (i:=i+2) (by omega))

def ground (a p x : Nat) := x<2*p+4 ∨ (a-3≤x ∧ x<a+p) ∨ (2*a-(p+3)≤x ∧ x<2*a+p)
theorem scan (h : p=4+2*n) (wide : 4*p+14≤a) : LastScan a p 0 (word a p n) :=
  LastScan.prefix (j:=7) (by omega) wide (by omega)
    (scanFirst (by omega) wide) (scanRest (by omega) wide h)

theorem groundEq (h : p=4+2*n) (wide : 4*p+14≤a) : active (word a p n) x ↔ ground a p x := by
  have S := scan h wide
  constructor
  · rintro ⟨t,v,r,rfl⟩
    obtain ⟨_,u,_⟩ := S.rank _ v r
    cases u <;> simp only [ground] <;> omega
  intro h
  unfold ground at h
  by_cases z : x=p
  · exact z.symm ▸ S.endPt
  by_cases q : x<p
  · exact S.reads (x+3) x (by omega) (by omega) (by unfold sites; omega)
  by_cases q : x<2*p+4
  · exact S.reads (x-(p+1)) x (by omega) (by omega) (by unfold sites; omega)
  by_cases q : x<a+p
  · exact S.reads (x-(a-3)) x (by omega) (by omega) (by unfold sites; omega)
  by_cases q : x<2*a-3
  · exact S.reads (x-(2*a-(p+3))+3) x (by omega) (by omega) (by unfold sites; omega)
  exact S.reads (x-(2*a-3)) x (by omega) (by omega) (by unfold sites; omega)

def verdict (a p n : Nat) := accepts (word a p n) 3
def bad (a p n : Nat) := accepts (word a p n) 2

theorem criterion (h : p=4+2*n) (wide : 4*p+14≤a) (sub : ∀ j, P j → ground a p j) :
    verdict a p n P ↔ ¬(bad a p n P ∨ ∃ x, P x ∧ verdict a p n (cut a (p+4) P x)) := by
  have e := test wired start (fun j=> Or.inl (rfl : j=j)) (scan h wide).order P
  have b : ∀ (x : Nat) (q : Prop), (ground a p x ∧ P x ∧ q) ↔ P x ∧ q :=
    fun x _=>⟨And.right,fun t=>⟨sub x t.1,t⟩⟩
  simp only [groundEq h wide,b] at e
  exact e
#print axioms criterion

end
end Current.Fan
