import ArchMark
import SplitBoard
import Layout
import ReadTail
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
structure Size (a c k n : Nat) : Prop where
  offset : n+1=c
  sum : c+k=a
  big : 6≤n
  wide : n≤k
  odd : k%2=1

theorem Size.region (s : Size a c k n) : Region a c := by
  obtain ⟨_,_,_,_,_⟩:=s
  unfold Region; omega

structure Ready (a c : Nat) (P : Pos) : Prop where
  ok : Gap.Closed a c P
  gen : ∀ x, a≤x → x≤2*a-c → P x

theorem closedCut (h : Gap.Closed a c P) (r : Region a c) (x) :
    Gap.Closed a c (cut a c P x) := by
  refine ⟨fun y p=>h.1 y p.1,?_⟩
  intro y p i b u d
  exact ⟨h.2 y p.1 i b u d, fun t=>p.2 (D.trans t ((Gap.physicalD r).mpr ⟨u,d⟩))⟩

theorem Ready.keep (s : Size a c k n) (h : Ready a c P) (e : 2*a≤x) :
    Ready a c (cut a c P x) := by
  refine ⟨closedCut h.ok s.region _,?_⟩
  obtain ⟨_,_,_⟩:=s.region
  intro y l u
  exact ⟨h.gen _ l u,by unfold D; omega⟩

theorem popRestrict {l r t : Nat} (u : t≤r)
    (h : ∀ z, l≤z → z<r → (Q z ↔ P z ∧ z<t)) :
    pop Q l r=pop P l t := by
  by_cases v : l≤t
  · rw [Rim.popAdd Q v u, pop0 (P:=Q) (l:=t) (r:=r)
      (fun z b f k=>Nat.not_lt.mpr b ((h z (by omega) f).mp k).2),Nat.add_zero]
    exact popEq fun z b f=>(h z b (by omega)).trans (and_iff_left f)
  rw [pop0 (P:=Q) (l:=l) (r:=r)
    (fun z b f k=>Nat.not_lt.mpr (show t≤z by omega) ((h z b f).mp k).2)]
  exact (pop0 fun z b f=>by omega).symm

theorem popAbove {l r t : Nat} (u : l≤t)
    (h : ∀ z, l≤z → z<r → (Q z ↔ P z ∧ t≤z)) :
    pop Q l r=pop P t r := by
  by_cases v : t≤r
  · rw [Rim.popAdd Q u v, pop0 (P:=Q) (l:=l) (r:=t)
      (fun z b f k=>Nat.not_le.mpr f ((h z b (by omega)).mp k).2),Nat.zero_add]
    exact popEq fun z b f=>(h z (by omega) f).trans (and_iff_left b)
  rw [pop0 (P:=Q) (l:=l) (r:=r)
    (fun z b f k=>Nat.not_le.mpr (show z<t by omega) ((h z b f).mp k).2)]
  exact (pop0 fun z b f=>by omega).symm

theorem counts (s : Size a c k n) (h : Ready a c P) (v : i≤k) :
    let Q := cut a c P (a+i)
    Gap.L a c Q=k ∧ Gap.M a c Q=pop P (2*a) (2*a+i) ∧
    Gap.N a c Q=pop P (2*a+k+(i+1)) (3*a) ∧
    (i<n → Gap.Z a c Q=pop P (3*a+1) (3*a+i)) ∧ (0<i → i<n → Gap.first a Q=bit P (3*a)) := by
  obtain ⟨_,_,_,_,_⟩:=s
  unfold Gap.L Gap.M Gap.N Gap.Z Gap.first
  refine ⟨?_,popRestrict (by omega) ?_,popAbove (by omega) ?_,fun _=>popRestrict (by omega) ?_,?_⟩
  · have d := popDrop (Q:=cut a c P (a+i)) (l:=a) (r:=2*a-c+1) (by omega) (by omega)
      (h.gen (a+i) (by omega) (by omega)) (by
        intro z b f;unfold cut D;apply and_congr_right;intro;omega)
    rw [popfull (fun z b f=>h.gen z b (by omega))] at d
    omega
  · intro z b f;unfold cut D;apply and_congr_right;intro;omega
  · intro z b f;unfold cut D;apply and_congr_right;intro;omega
  · intro z b f;unfold cut D;apply and_congr_right;intro;omega
  intro t y
  unfold bit
  rw [show cut a c P (a+i) (3*a) = P (3*a) by
    apply propext;unfold cut D;exact and_iff_left (by omega)]
#print axioms counts
end
end Current.Wide.Arch

