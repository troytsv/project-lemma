module

public import Lemma033.NutDegreeCounting
public import Lemma033.NutDegreeGrid

@[expose] public section

section
noncomputable section
open Nut19 Classical Finset
namespace NutDensity

/-- The necessary numerical condition at odd order. -/
def admissible (n d : ℕ) : Prop := 0<d ∧ Even d ∧ ¬ Nat.Coprime n d

variable {n d : ℕ}
theorem necessary (o : Odd n) (h : regularOrder n d) : admissible n d := by
  refine ⟨?_,regular_limits o h⟩
  obtain ⟨W,fin,_,G,_,_,ed,r⟩ := h
  exact degree_pos r ed

theorem families.regular {u : ℝ} (a : families n d u) (pos : 0<u) : regularOrder n d := by
  obtain ⟨W,I,f,g,k,t,F,h,_⟩ := a
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by exact_mod_cast pos.trans_le t)
  exact ⟨W,f,k,F i,h i⟩

theorem decompose (o : Odd n) (a : admissible n d) :
    ∃ h B : ℕ, 3≤h ∧ Odd h ∧ h∣n ∧ 0<B ∧ d=2*h*B := by
  obtain ⟨pd,even,c⟩ := a
  have e : ∃ h : ℕ, h.Prime ∧ h∣n ∧ h∣d := by
    by_contra! ne
    exact c (Nat.coprime_of_dvd ne)
  obtain ⟨h,prime,u,v⟩ := e
  have y := Nat.odd_mul.mp (show Odd (h*(n/h)) by rw [Nat.mul_div_cancel' u]; exact o)
  have g : 3 ≤ h := by have := prime.one_lt; have := Nat.odd_iff.mp y.1; omega
  obtain ⟨B,k⟩ := (Nat.coprime_two_left.mpr y.1).mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp even) v
  exact ⟨h,B,g,y.1,u,Nat.pos_of_mul_pos_left (show 0 < 2*h*B by rwa [← k]),k⟩

theorem degree_lower (o : Odd n) (a : regularOrder n d) : 2*n.minFac ≤ d := by
  obtain ⟨h,B,t,_,u,b,rfl⟩ := decompose o (necessary o a)
  exact (Nat.mul_le_mul_left 2 (Nat.minFac_le_of_dvd (by omega) u)).trans
    (Nat.le_mul_of_pos_right _ b)

namespace Lift

def bound (D : ℕ) := 8*D^2+D+1

def supply (D U N : ℕ) :=
  ∃ q w : ℕ, q.Prime ∧ w.Prime ∧ bound D < q ∧ q < w ∧ w ≤ U ∧
    D.factorial∣q-1 ∧ D.factorial∣w-1 ∧
    q∣N ∧ ¬q*q∣N ∧ w∣N ∧ ¬w*w∣N

theorem supplies (D : ℕ) : Often (supply D) := by
  let : NeZero D.factorial := ⟨Nat.factorial_ne_zero D⟩
  intro ε he
  obtain ⟨A,a,f⟩ := find_once D.factorial (bound D) _ (half_pos he)
  obtain ⟨B,b,g⟩ := find_once D.factorial A _ (half_pos he)
  refine ⟨B,max a b,fun U hu N hn => ?_⟩
  refine (misses_pair (P:=once D.factorial (bound D) A) (Q:=once D.factorial A U) ?_ N).trans
    ((add_le_add (f A le_rfl _ (le_of_max_le_left hn)) (g U hu N (le_of_max_le_right hn))).trans
      (by rw [← add_mul,add_halves]))
  rintro n ⟨p,hp,x,y,z,r,t⟩ ⟨q,hq,u,v,w,i,j⟩
  exact ⟨p,q,hp,hq,x,y.trans_lt u,v,z,w,r,t,i,j⟩

end Lift
end NutDensity
end
end

section
/-! All admissible degrees below a prescribed bound, simultaneously. -/
noncomputable section
open Finset Classical
namespace NutDensity.Lift
variable {D U n d : ℕ}

def scale (D U : ℕ) := (D+1)*U*U
def ratio (D U : ℕ) : ℝ := 1/(40*((scale D U):ℝ)^2)

theorem ratio_pos (D : ℕ) (u : 0<U) : 0 < ratio D U := by
  unfold ratio scale
  positivity

theorem supply.realize (h : supply D U n) (o : Odd n)
    (large : 5*scale D U ≤ n) (a : admissible n d) (small : d≤D) :
    families n d (ratio D U * (n:ℝ)^2) := by
  obtain ⟨m,B,lo,y,dv,pos,rfl⟩ := decompose o a
  obtain ⟨q,w,hq,hw,lq,lw,u,s,t,v,b,e,z⟩ := h
  have mD : m≤D := (Nat.le_of_dvd a.1 (by exact dvd_mul_of_dvd_left (dvd_mul_left m 2) B)).trans small
  have bD : B≤D := (Nat.le_of_dvd a.1 (dvd_mul_left _ _)).trans small
  have l : m<q := by unfold bound at lq; omega
  have g : 8*B^2<w := by unfold bound at lq; nlinarith
  have cp : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) l)).symm
  have cw : Nat.Coprime m w := (hw.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (l.trans lw))).symm
  have qw : Nat.Coprime q w := (Nat.coprime_primes hq hw).mpr lw.ne
  obtain ⟨r,rfl⟩ := (cw.mul_left qw).mul_dvd_of_dvd_of_dvd
    (cp.mul_dvd_of_dvd_of_dvd dv v) e
  have qr : Nat.Coprime q r := hq.coprime_iff_not_dvd.mpr (fun k =>
    b (Nat.mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_left ..) w) k))
  have wr : Nat.Coprime w r := hw.coprime_iff_not_dvd.mpr (fun k =>
    z (Nat.mul_dvd_mul (dvd_mul_left ..) k))
  have index : m*q*w ≤ scale D U :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (lw.le.trans u)) u
  have su : 0 < scale D U := lt_of_lt_of_le (by have := hq.pos; have := hw.pos; positivity) index
  have rlarge : 5 ≤ r := by
    apply Nat.le_of_mul_le_mul_left _ su
    rw [mul_comm _ 5]
    exact large.trans (Nat.mul_le_mul_right r index)
  have f := abundance lo y pos hq hw l g
    ((Nat.dvd_factorial (by omega : 0<m-1) (by omega)).trans s)
    ((Nat.dvd_factorial pos bD).trans t) (qr.mul_right qw) wr (Nat.odd_mul.mp o).2 rlarge
  apply f.mono
  have c : (↑(m*q*w*r):ℝ)^2 ≤ ((scale D U:ℝ)*r)^2 := by
    exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_right r index) 2
  have up : 0<U := hw.pos.trans_le u
  refine (mul_le_mul_of_nonneg_left c (ratio_pos D up).le).trans_eq ?_
  unfold ratio
  have nz : (scale D U:ℝ) ≠ 0 := by positivity
  field_simp

end NutDensity.Lift
end
end

section
noncomputable section
open Finset Classical
namespace NutDensity

def prescribed (D : ℕ) (c : ℝ) (n : ℕ) :=
  ∀ d≤D, admissible n d ↔ families n d (c*(n:ℝ)^2)

def oddMiss (P : ℕ → Prop) (N : ℕ) : ℝ :=
  ((range N).filter fun i => ¬P (2*i+1)).card

theorem odd_transfer {P : ℕ → Prop} {ε : ℝ} {N : ℕ}
    (m : misses (fun n => Odd n → P n) (2*N) ≤ ε/2 * ↑(2*N)) :
    oddMiss P N ≤ ε * N := by
  rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at m
  apply le_trans _ m
  unfold misses oddMiss
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun i => 2*i+1)
  · intro i hi
    obtain ⟨lt,g⟩ := mem_filter.mp hi
    have := mem_range.mp lt
    simp only [mem_coe,mem_filter,mem_range]
    exact ⟨by omega,fun p => g (p ⟨i,rfl⟩)⟩
  · intro i _ j _ H
    change 2*i+1=2*j+1 at H
    omega

theorem prescriptions (D : ℕ) : Typical (prescribed D) := by
  intro ε he
  obtain ⟨T,b,h⟩ := Lift.supplies D (ε/2/2) (half_pos (half_pos he))
  let U := T+1
  let L := 5*Lift.scale D U
  obtain ⟨B,hb⟩ := (Almost.late L (P:=fun n => L≤n) (fun _ a => a))
    (ε/2/2) (half_pos (half_pos he))
  have hp := Lift.ratio_pos D (show 0<U by unfold U; omega)
  refine ⟨Lift.ratio D U,hp,max b B,fun N hn => ?_⟩
  apply odd_transfer
  refine (misses_pair (P:=Lift.supply D U) (Q:=fun n => L≤n) ?_ (2*N)).trans ?_
  · intro n s l o d le
    refine ⟨fun a => s.realize o l a le,fun f => necessary o (f.regular ?_)⟩
    have := o.pos
    positivity
  exact (add_le_add (h U (by unfold U; omega) (2*N) (by omega)) (hb (2*N) (by omega))).trans
    (by rw [← add_mul,add_halves])

theorem nearly_degree (d : ℕ) :
    OddAlmost (fun n => regularOrder n d ↔ admissible n d) := by
  intro ε he
  obtain ⟨c,p,B,v⟩ := prescriptions d ε he
  refine ⟨B,fun N hn => ?_⟩
  have m (i) (t : prescribed d c (2*i+1)) : regularOrder (2*i+1) d ↔ admissible (2*i+1) d :=
    ⟨necessary ⟨i,rfl⟩,fun a => ((t d le_rfl).mp a).regular (by positivity)⟩
  exact (misses_mono (P:=fun i => prescribed d c (2*i+1))
    (Q:=fun i => regularOrder (2*i+1) d ↔ admissible (2*i+1) d) m N).trans (v N hn)

def least (c : ℝ) (n : ℕ) :=
  families n (2*n.minFac) (c*(n:ℝ)^2) ∧ ∀ d, regularOrder n d → 2*n.minFac≤d

set_option maxHeartbeats 500000 in
theorem least_degree : Typical least := by
  intro ε he
  obtain ⟨D,b,f⟩ := find_once 1 2 (ε/2/2) (half_pos (half_pos he))
  obtain ⟨c,hc,B,h⟩ := prescriptions (2*D) (ε/2) (half_pos he)
  refine ⟨c,hc,max b B,fun N hn => ?_⟩
  have cover : oddMiss (once 1 2 D) N ≤ ε/2*N :=
    odd_transfer (P:=once 1 2 D) (ε:=ε/2) (N:=N) ((misses_mono (P:=once 1 2 D)
      (Q:=fun n => Odd n → once 1 2 D n) (fun _ k _ => k) _).trans
      (f D le_rfl (2*N) (by omega)))
  have g (n) (o : Odd n) (k : once 1 2 D n) (s : prescribed (2*D) c n) : least c n := by
    obtain ⟨p,_,l,u,_,dv,_⟩ := k
    have y : n≠1 := by intro e; rw [e] at dv; have := Nat.le_of_dvd (by decide : 0<1) dv; omega
    have a := Nat.minFac_prime y
    have d := Nat.minFac_le_of_dvd (by omega : 2≤p) dv
    refine ⟨(s _ (Nat.mul_le_mul_left 2 (d.trans u))).mp
      ⟨by have := a.pos; positivity,even_iff_two_dvd.mpr (dvd_mul_right ..),fun co => ?_⟩,
      fun _ t => degree_lower o t⟩
    exact a.not_dvd_one (show n.minFac∣1 from
      (show Nat.gcd n (2*n.minFac) = 1 from co) ▸
        Nat.dvd_gcd (Nat.minFac_dvd _) (dvd_mul_left ..))
  let A := fun i => once 1 2 D (2*i+1)
  let Z := fun i => prescribed (2*D) c (2*i+1)
  exact (misses_pair (P:=A) (Q:=Z) (R:=fun i => least c (2*i+1))
    (fun i => g _ ⟨i,rfl⟩) N).trans ((add_le_add cover (h N (by omega))).trans
      (by rw [←add_mul,add_halves]))

end NutDensity
end
end

section
noncomputable section
open Finset Classical
namespace NutDensity

def reduced (d M : ℕ) := ((range M).filter (Nat.Coprime d)).card

theorem block (d k r : ℕ) : reduced d (k*d+r) = reduced d (k*d)+reduced d r := by
  unfold reduced
  rw [card_filter,sum_range_add,card_filter,card_filter]
  refine congrArg (_+·) (sum_congr rfl (fun i _ => ?_))
  simp only [add_comm (k*d),Nat.coprime_add_mul_right_right]

theorem blocks (d k : ℕ) : reduced d (k*d)=k*d.totient := by
  induction k with
  | zero => simp [reduced]
  | succ k ih =>
    rw [Nat.succ_mul,block,ih,Nat.succ_mul]
    exact congrArg (_+·) (Nat.totient_eq_card_coprime d).symm

theorem discrepancies (d M : ℕ) (p : 0<d) :
    |(reduced d M:ℝ) - (M:ℝ)*d.totient/d| ≤ d := by
  let k := M/d
  let t := M%d
  have add : M=k*d+t := by rw [mul_comm]; exact (Nat.div_add_mod ..).symm
  have l : t<d := Nat.mod_lt _ p
  have u : reduced d t ≤ t := (card_filter_le ..).trans_eq (card_range _)
  have dp : (0:ℝ)<d := by exact_mod_cast p
  have g : (reduced d t:ℝ)≤d := by exact_mod_cast u.trans l.le
  have a : (t:ℝ)*d.totient/d ≤ d := by
    rw [div_le_iff₀ dp]
    exact_mod_cast Nat.mul_le_mul l.le (Nat.totient_le _)
  have eq : (reduced d M:ℝ) - (M:ℝ)*d.totient/d =
      (reduced d t:ℝ) - (t:ℝ)*d.totient/d := by
    rw [add,block,blocks]
    push_cast
    field_simp
    ring
  rw [eq,abs_le]
  constructor
  · linarith [show 0≤(reduced d t:ℝ) by positivity]
  linarith [show (0:ℝ)≤(t:ℝ)*d.totient/d by positivity]

theorem odd_reduced {d : ℕ} (e : Even d) (N : ℕ) :
    ((range N).filter (fun i => Nat.Coprime (2*i+1) d)).card = reduced d (2*N) := by
  apply card_bij (fun i _ => 2*i+1)
  · intro i h
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp a; omega),b.symm⟩
  · intro i _ j _ h
    change 2*i+1=2*j+1 at h
    omega
  intro i hi
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨u,rfl⟩ := Nat.coprime_two_left.mp
    (Nat.Coprime.coprime_dvd_left (even_iff_two_dvd.mp e) b)
  have := mem_range.mp a
  exact ⟨u,mem_filter.mpr ⟨mem_range.mpr (by omega),b.symm⟩,rfl⟩

end NutDensity
end
end

section
/-! Natural density relative to odd positive orders. -/
noncomputable section
open Finset Classical
namespace NutDensity

def degreeCount (d N : ℕ) := ((range N).filter fun i => regularOrder (2*i+1) d).card

theorem complement {d : ℕ} (p : 0<d) (e : Even d) (N : ℕ) :
    (degreeCount d N : ℝ) + reduced d (2*N) +
    oddMiss (fun n => regularOrder n d ↔ admissible n d) N = N := by
  unfold degreeCount oddMiss
  rw [← odd_reduced e,← Nat.cast_add,← Nat.cast_add]
  apply congrArg Nat.cast
  rw [card_filter,card_filter,card_filter,←sum_add_distrib,←sum_add_distrib]
  trans ∑ _∈range N, (1:ℕ)
  · apply sum_congr rfl
    intro i _
    by_cases h : regularOrder (2*i+1) d
    · have a := necessary (show Odd (2*i+1) from ⟨i,rfl⟩) h
      simp [h,a,a.2.2]
    by_cases t : (2*i+1).Coprime d
    · have no : ¬admissible (2*i+1) d := fun g => g.2.2 t
      simp [t,no,h]
    have a : admissible (2*i+1) d := ⟨p,e,t⟩
    simp [t,a,h]
  simp

theorem degree_density {d : ℕ} (p : 0<d) (e : Even d) :
    ∀ ε : ℝ, 0<ε → ∃ B : ℕ, ∀ N ≥ B,
    |(degreeCount d N:ℝ)/N - (1 - 2*(d.totient:ℝ)/d)| ≤ ε := by
  intro ε he
  obtain ⟨C,a⟩ := nearly_degree d _ (half_pos he)
  obtain ⟨L,t⟩ := exists_nat_gt ((d:ℝ)/(ε/2))
  refine ⟨max C L,fun N hn => ?_⟩
  have u := t.trans_le (show (L:ℝ) ≤ N by exact_mod_cast (le_of_max_le_right hn))
  have np : (0:ℝ)<N := lt_trans (by positivity) u
  have z := (div_lt_iff₀' (half_pos he)).mp u
  have m : oddMiss (fun n => regularOrder n d ↔ admissible n d) N ≤ ε/2*N :=
    a N (le_of_max_le_left hn)
  have non : 0 ≤ oddMiss (fun n => regularOrder n d ↔ admissible n d) N := by
    unfold oddMiss; positivity
  have f := abs_le.mp (discrepancies d (2*N) p)
  push_cast at f
  rw [show 2*(N:ℝ)*d.totient/d = (2*(d.totient:ℝ)/d)*N by ring] at f
  have g := complement p e N
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add,div_le_iff₀ np]
    linarith
  rw [sub_le_comm,le_div_iff₀ np]
  linarith

end NutDensity
end
end

section
noncomputable section
open Finset Nut19 Classical
namespace NutDensity
variable {P : ℕ → Prop} {h d : ℕ}

theorem OddAlmost.exists_order (a : OddAlmost P) : ∃ n, Odd n ∧ P n := by
  by_contra! bad
  obtain ⟨B,hB⟩ := a (1/2) (by norm_num)
  have t := hB (B+1) (by omega)
  have eq : ((range (B+1)).filter fun i => ¬P (2*i+1)) = range (B+1) :=
    filter_true_of_mem (fun i _ => bad _ ⟨i,rfl⟩)
  have g : ((B+1:ℕ):ℝ) ≤ (1/2:ℝ)*↑(B+1:ℕ) := by
    simpa only [eq,card_range] using t
  linarith [show 0<((B+1:ℕ):ℝ) by positivity]

theorem along_multiples (o : Odd h) (a : 3≤h) {B : ℕ} (p : 0<B) :
    Typical (fun c n => families (h*n) (2*h*B) (c*(↑(h*n):ℝ)^2)) := by
  intro ε hε
  have hp : (0:ℝ)<h := by positivity
  obtain ⟨c,hc,L,v⟩ := prescriptions (2*h*B) (ε/h) (div_pos hε hp)
  refine ⟨c,hc,L,fun N hn => ?_⟩
  have he := v (h*N) (hn.trans (Nat.le_mul_of_pos_left _ o.pos))
  rw [Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hp.ne'] at he
  refine le_trans ?_ he
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun i => h*i+h/2)
  · intro i hi
    obtain ⟨l,k⟩ := mem_filter.mp hi
    apply mem_filter.mpr
    constructor
    · have s := Nat.mul_le_mul_left h (mem_range.mp l)
      rw [Nat.mul_succ] at s
      exact mem_range.mpr (show h*i+h/2 < h*N by omega)
    intro g
    have eq : 2*(h*i+h/2)+1=h*(2*i+1) := by
      have t := Nat.odd_iff.mp o
      rw [mul_add,mul_add h,mul_one,mul_left_comm 2]
      omega
    rw [eq] at g
    apply k
    apply (g _ le_rfl).mp
    refine ⟨by positivity,even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_right ..) _),?_⟩
    intro u
    have l := Nat.dvd_gcd (dvd_mul_right h (2*i+1))
      (dvd_mul_of_dvd_left (dvd_mul_left h 2) B)
    rw [show Nat.gcd (h*(2*i+1)) (2*h*B)=1 from u] at l
    have := Nat.le_of_dvd (by decide : 0<1) l
    omega
  · intro i _ j _ eq
    exact Nat.eq_of_mul_eq_mul_left o.pos (Nat.add_right_cancel eq)

theorem possible_degrees (d : ℕ) : (∃ n, Odd n ∧ regularOrder n d) ↔
    ∃ h B : ℕ, 3≤h ∧ Odd h ∧ 0<B ∧ d=2*h*B := by
  constructor
  · rintro ⟨n,o,f⟩
    obtain ⟨h,B,a,u,_,p,v⟩ := decompose o (necessary o f)
    exact ⟨h,B,a,u,p,v⟩
  rintro ⟨h,B,a,u,p,rfl⟩
  have many : OddAlmost (fun n => regularOrder (h*n) (2*h*B)) := by
    intro ε he
    obtain ⟨c,hc,L,v⟩ := along_multiples u a p ε he
    let P := fun i => families (h*(2*i+1)) (2*h*B) (c*(↑(h*(2*i+1)):ℝ)^2)
    let Q := fun i => regularOrder (h*(2*i+1)) (2*h*B)
    exact ⟨L,fun N hn => (misses_mono (P:=P) (Q:=Q)
      (fun _ f => f.regular (by positivity)) N).trans (v N hn)⟩
  obtain ⟨n,g,f⟩ := many.exists_order
  exact ⟨h*n,u.mul g,f⟩

theorem odd_orders : OddAlmost ExistsNutOfOrder := by
  intro ε he
  obtain ⟨c,hc,B,v⟩ := least_degree ε he
  exact ⟨B,fun N hn => (misses_mono (P:=fun i => least c (2*i+1))
    (Q:=fun i => ExistsNutOfOrder (2*i+1))
    (fun _ t => t.1.exists_graph (by positivity)) N).trans (v N hn)⟩

end NutDensity
end
end
