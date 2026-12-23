module

public import Lemma033.NutDegreeTypical

@[expose] public section

/-! Simultaneous degree laws for nut graphs at odd orders. -/
noncomputable section
open Finset Classical
namespace NutDensity

variable {n d D k L : ℕ}

def atMost (D n : ℕ) : Prop := ∃ d ≤ D, regularOrder n d

def minimumIs (d n : ℕ) : Prop :=
  regularOrder n d ∧ ∀ e, regularOrder n e → d ≤ e

def oddProportion (P : ℕ → Prop) (N : ℕ) : ℝ :=
  (((range N).filter fun i => P (2*i+1)).card : ℝ) / N

def density (P : ℕ → Prop) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ N ≥ B, |oddProportion P N - r| ≤ ε

private theorem card_gap (P Q : ℕ → Prop) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - (((range N).filter Q).card : ℝ)| ≤
      (((range N).filter fun i => ¬(P i ↔ Q i)).card : ℝ) := by
  let s := (range N).filter fun i => ¬ (P i ↔ Q i)
  have countOf (R S : ℕ → Prop) (h : ∀ i, R i → ¬S i → ¬(P i ↔ Q i)) :
      (((range N).filter R).card : ℝ) ≤ (((range N).filter S).card : ℝ) + s.card := by
    rw [← Nat.cast_add]
    apply Nat.cast_le.mpr
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro i hi
    obtain ⟨n,r⟩ := mem_filter.mp hi
    by_cases u : S i
    · exact mem_union_left _ (mem_filter.mpr ⟨n,u⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨n,h i r u⟩)
  have u := countOf P Q (fun _ p nq e => nq (e.mp p))
  have v := countOf Q P (fun _ q np e => np (e.mpr q))
  change _ ≤ (s.card : ℝ)
  rw [abs_le]
  constructor <;> linarith

theorem density.congr {P Q : ℕ → Prop} {r : ℝ} (l : density P r)
    (g : OddAlmost (fun n => P n ↔ Q n)) : density Q r := by
  intro ε he
  obtain ⟨b,hb⟩ := l _ (half_pos he)
  obtain ⟨c,hc⟩ := g _ (half_pos he)
  refine ⟨max 1 (max b c), fun N hN => ?_⟩
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have a := hb N (by omega)
  have d : |oddProportion P N - oddProportion Q N| ≤ ε/2 := by
    unfold oddProportion
    rw [← sub_div,abs_div,abs_of_pos hn,div_le_iff₀ hn]
    apply le_trans (card_gap (fun i => P (2*i+1)) (fun i => Q (2*i+1)) N)
    apply le_trans _ (hc N (by omega))
    apply le_of_eq
    apply congrArg Nat.cast
    apply congrArg Finset.card
    congr 1

  rw [abs_le] at d a ⊢
  constructor <;> linarith

theorem density_reduced {d : ℕ} (p : 0<d) (e : Even d) :
    density (fun m => Nat.Coprime m d) (2 * (d.totient:ℝ)/d) := by
  intro ε he
  obtain ⟨b,hb⟩ := exists_nat_gt ((d:ℝ)/ε)
  refine ⟨b,fun N hn => ?_⟩
  have t := hb.trans_le (show (b:ℝ) ≤ N by exact_mod_cast hn)
  have np : (0:ℝ)<N := lt_trans (by positivity) t
  have z := (div_lt_iff₀' he).mp t
  have f := discrepancies d (2*N) p
  push_cast at f
  unfold oddProportion
  rw [div_sub' np.ne', abs_div, abs_of_pos np, div_le_iff₀ np]
  rw [show (N:ℝ)*(2*d.totient/d) = 2*N*d.totient/d by ring]
  rw [← odd_reduced e N] at f
  refine le_trans (le_of_eq ?_) (f.trans z.le)
  apply congrArg (fun v : ℕ => |(v:ℝ) - 2*N*d.totient/d|)
  apply congrArg Finset.card
  congr 1



private theorem fact_has {p D : ℕ} (pr : p.Prime) (u : p ∣ D.factorial) : p ≤ D := by
  induction D with
  | zero => exact (pr.not_dvd_one u).elim
  | succ D step =>
    rw [Nat.factorial_succ,pr.dvd_mul] at u
    exact u.elim (Nat.le_of_dvd (by omega)) (fun h => le_trans (step h) (by omega))

private theorem coprime_criterion {m : ℕ} (hm : m≠1) :
    Nat.Coprime m D.factorial ↔ D<m.minFac := by
  constructor
  · intro c
    by_contra! e
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨_,Nat.minFac_prime hm,Nat.minFac_dvd _,Nat.dvd_factorial (Nat.minFac_pos _) e⟩ c
  intro l
  by_contra h
  obtain ⟨p,r,a,b⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact not_le.mpr l ((Nat.minFac_le_of_dvd r.two_le a).trans (fact_has r b))

theorem minimum_almost : OddAlmost (fun n => minimumIs (2*n.minFac) n) := by
  intro ε e
  obtain ⟨c,hc,b,g⟩ := least_degree _ e
  refine ⟨b,fun N hn => ?_⟩
  refine le_trans ?_ (g N hn)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨s,u⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨s,fun v => u ⟨v.1.regular (by positivity),v.2⟩⟩

theorem among_multiples {P : ℕ → Prop} (ok : OddAlmost P) {h : ℕ} (o : Odd h) :
    OddAlmost (fun n => P (h*n)) := by
  intro ε e
  have hp : (0:ℝ)<h := by exact_mod_cast o.pos
  obtain ⟨b,g⟩ := ok (ε/h) (div_pos e hp)
  refine ⟨b,fun N hn => ?_⟩
  have upper := g (h*N) (hn.trans (Nat.le_mul_of_pos_left _ o.pos))
  rw [Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ hp.ne'] at upper
  refine le_trans ?_ upper
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun i => h*i+h/2)
  · intro i hi
    obtain ⟨s,q⟩ := mem_filter.mp hi
    have t := Nat.mul_le_mul_left h (mem_range.mp s)
    rw [Nat.mul_succ] at t
    refine mem_filter.mpr ⟨mem_range.mpr (show h*i+h/2<h*N by have := o.pos; omega),?_⟩
    have eq : 2*(h*i+h/2)+1=h*(2*i+1) := by
      have := Nat.odd_iff.mp o
      rw [mul_add,mul_add h,mul_one,mul_left_comm 2]
      omega
    exact fun z => q (by rwa [eq] at z)
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left o.pos (Nat.add_right_cancel eq)

private theorem minimum_order_ne_one {m : ℕ} (o : Odd m)
    (a : minimumIs (2*m.minFac) m) : m≠1 := by
  intro e
  exact (necessary o a.1).2.2 (by simp [e])

theorem odd_mono {P Q : ℕ → Prop} (a : OddAlmost P) (f : ∀ i, P (2*i+1) → Q (2*i+1)) :
    OddAlmost Q := by
  intro ε h
  obtain ⟨b,r⟩ := a ε h
  refine ⟨b,fun N hn => le_trans ?_ (r N hn)⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨v,u⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨v,fun z => u (f i z)⟩

theorem cutoff_tail (D : ℕ) (h : 2≤D) :
    density (fun m => ¬ atMost (2*D) m)
      (2 * (D.factorial.totient:ℝ) / D.factorial) := by
  apply (density_reduced (Nat.factorial_pos D)
      (even_iff_two_dvd.mpr (Nat.dvd_factorial (by decide : 0<2) h))).congr
  apply odd_mono minimum_almost
  intro i a
  let m := 2*i+1
  have z : m≠1 := minimum_order_ne_one ⟨i,rfl⟩ a
  change Nat.Coprime m D.factorial ↔ ¬ atMost (2*D) m
  rw [coprime_criterion z]
  constructor
  · rintro t ⟨d,l,r⟩
    have ge : 2*m.minFac≤d := a.2 d r
    omega
  intro no
  by_contra! lt
  exact no ⟨2*m.minFac,by omega,a.1⟩

theorem cutoff_density (D : ℕ) (h : 2≤D) :
    density (atMost (2*D)) (1-2 * (D.factorial.totient:ℝ) / D.factorial) := by
  intro ε he
  obtain ⟨b,g⟩ := cutoff_tail D h ε he
  refine ⟨max 1 b,fun N hn => ?_⟩
  have v := g N (by omega)
  have pos : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have t : oddProportion (atMost (2*D)) N +
      oddProportion (fun m => ¬ atMost (2*D) m) N = 1 := by
    unfold oddProportion
    rw [← add_div,div_eq_iff pos.ne',one_mul,← Nat.cast_add]
    apply congrArg Nat.cast
    refine Eq.trans ?_ (card_range N)
    apply Eq.trans _ (card_filter_add_card_filter_not (s:=range N) (fun i => atMost (2*D) (2*i+1)))
    congr 3

  rw [abs_le] at v ⊢
  constructor <;> linarith

/-- The least regular degree law on all odd multiples of a fixed odd prime. -/
theorem prime_multiples {p : ℕ} (pr : p.Prime) (o : Odd p) :
    density (fun n => minimumIs (2*p) (p*n))
      (2 * ((p-1).factorial.totient:ℝ) / (p-1).factorial) := by
  have lp : 3 ≤ p := by
    have := pr.two_le
    have := Nat.odd_iff.mp o
    omega
  apply (density_reduced (Nat.factorial_pos (p-1))
    (even_iff_two_dvd.mpr (Nat.dvd_factorial (by decide : 0<2) (by omega)))).congr
  apply odd_mono (among_multiples minimum_almost o)
  intro i a
  let m := p*(2*i+1)
  have ne : m≠1 := minimum_order_ne_one (o.mul ⟨i,rfl⟩) a
  have crit : Nat.Coprime p (p-1).factorial := pr.coprime_iff_not_dvd.mpr
    (fun d => by have := fact_has pr d; omega)
  have eq := coprime_criterion (D:=p-1) ne
  unfold m at eq
  rw [Nat.coprime_mul_iff_left, and_iff_right crit] at eq
  rw [eq]
  change p-1<m.minFac ↔ minimumIs (2*p) m
  have le : m.minFac ≤ p := Nat.minFac_le_of_dvd pr.two_le (dvd_mul_right ..)
  constructor
  · intro t
    have b' : m.minFac=p := by omega
    rw [← b']
    exact a
  intro b'
  have t : 2*p ≤ 2*m.minFac := b'.2 _ a.1
  omega

theorem seventeen_density : density (fun n => minimumIs 34 (17*n)) (384/1001) := by
  have h := prime_multiples (p:=17) (by decide) (by decide)
  suffices (2:ℝ) * (Nat.totient (Nat.factorial 16) : ℝ) / Nat.factorial 16 = 384/1001 by
    rw [← this]
    exact h
  have f : Nat.factorial 16 = 2^15 * (3^6 * (5^3 * (7^2 * (11 * 13)))) := by decide
  rw [f, Nat.totient_mul (by decide : Nat.Coprime (2^15) (3^6 * (5^3 * (7^2 * (11 * 13))))),
    Nat.totient_mul (by decide : Nat.Coprime (3^6) (5^3 * (7^2 * (11 * 13)))),
    Nat.totient_mul (by decide : Nat.Coprime (5^3) (7^2 * (11 * 13))),
    Nat.totient_mul (by decide : Nat.Coprime (7^2) (11 * 13)),
    Nat.totient_mul (by decide : Nat.Coprime 11 13),
    Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide : 0<15),
    Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide : 0<6),
    Nat.totient_prime_pow (by decide : Nat.Prime 5) (by decide : 0<3),
    Nat.totient_prime_pow (by decide : Nat.Prime 7) (by decide : 0<2),
    Nat.totient_prime (by decide : Nat.Prime 11), Nat.totient_prime (by decide : Nat.Prime 13)]
  norm_num

/-- One exception set and a common lower bound across the degree requirements. -/
def simultaneous (D k L n : ℕ) (u : ℝ) : Prop :=
  (∀ d ≤ D, (regularOrder n d ↔ admissible n d) ∧ (admissible n d → families n d u)) ∧
  minimumIs (2*n.minFac) n ∧ families n (2*n.minFac) u ∧
  several k (fun d => L < d ∧ regularOrder n d ∧ families n d u)

theorem simultaneous.mono {u v : ℝ} (g : simultaneous D k L n u) (s : v ≤ u) :
    simultaneous D k L n v := by
  obtain ⟨a,b,h,S,hs,c⟩ := g
  refine ⟨fun d le => ⟨(a d le).1,fun e => ((a d le).2 e).mono s⟩,b,h.mono s,S,hs,?_⟩
  intro i hi
  obtain ⟨j,y,z⟩ := c i hi
  exact ⟨j,y,z.mono s⟩

private theorem combine (i : ℕ) {a b c u : ℝ}
    (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (au : u ≤ a) (bu : u ≤ b) (cu : u ≤ c)
    (f : prescribed D a (2*i+1)) (g : least b (2*i+1)) (h : rich k L c (2*i+1)) :
    simultaneous D k L (2*i+1) (u*(↑(2*i+1 : ℕ):ℝ)^2) := by
  obtain ⟨S,s,h⟩ := h
  refine ⟨fun d l => ⟨⟨necessary ⟨i,rfl⟩, fun e => ((f d l).mp e).regular (by positivity)⟩,
    fun e => ((f d l).mp e).mono (mul_le_mul_of_nonneg_right au (sq_nonneg _))⟩,
    ⟨g.1.regular (by positivity),g.2⟩,g.1.mono (mul_le_mul_of_nonneg_right bu (sq_nonneg _)),
    S,s,?_⟩
  intro d hd
  obtain ⟨e,v⟩ := h d hd
  exact ⟨e,v.regular (by positivity),v.mono (mul_le_mul_of_nonneg_right cu (sq_nonneg _))⟩

theorem simultaneous_degrees (D k L : ℕ) :
    Typical (fun c n => simultaneous D k L n (c*(n:ℝ)^2)) := by
  intro ε he
  have q : 0<ε/3 := by positivity
  obtain ⟨a,pa,A,fa⟩ := prescriptions D _ q
  obtain ⟨b,pb,B,fb⟩ := least_degree _ q
  obtain ⟨c,pc,C,fc⟩ := typical_rich k L _ q
  let x := min a (min b c)
  have xa : x ≤ a := min_le_left ..
  have xb : x ≤ b := (min_le_right ..).trans (min_le_left ..)
  have xc : x ≤ c := (min_le_right ..).trans (min_le_right ..)
  refine ⟨x,lt_min pa (lt_min pb pc),max A (max B C),fun N hn => ?_⟩
  let P := fun i => prescribed D a (2*i+1)
  let Q := fun i => least b (2*i+1)
  let R := fun i => rich k L c (2*i+1)
  let T := fun i => simultaneous D k L (2*i+1) (x*(↑(2*i+1 : ℕ):ℝ)^2)
  apply le_trans (misses_pair (P:=P) (Q:=fun i => Q i ∧ R i) (R:=T)
    (fun i p u => combine i pa pb pc xa xb xc p u.1 u.2) N)
  have e : misses (fun i => Q i ∧ R i) N ≤ ε/3*N + ε/3*N :=
    (misses_pair (P:=Q) (Q:=R) (fun _ u v => And.intro u v) N).trans
      (add_le_add (fb N (by omega)) (fc N (by omega)))
  exact (add_le_add (fa N (by omega)) e).trans (by linarith)

theorem subquadratic (D k L : ℕ) (f : ℕ → ℕ)
    (small : ∀ c : ℝ, 0<c → ∃ M : ℕ, ∀ n ≥ M, (f n:ℝ) ≤ c*(n:ℝ)^2) :
    OddAlmost (fun n => simultaneous D k L n (f n)) := by
  intro ε he
  obtain ⟨c,hc,B,g⟩ := simultaneous_degrees D k L _ (half_pos he)
  obtain ⟨M,m⟩ := small c hc
  have late : Almost (fun i => M≤2*i+1) := Almost.late M (fun _ h => by omega)
  obtain ⟨C,v⟩ := late _ (half_pos he)
  refine ⟨max B C,fun N hn => ?_⟩
  let P := fun i => simultaneous D k L (2*i+1) (c*(↑(2*i+1 : ℕ):ℝ)^2)
  let Q := fun i => M≤2*i+1
  let R := fun i => simultaneous D k L (2*i+1) (f (2*i+1))
  exact (misses_pair (P:=P) (Q:=Q) (R:=R) (fun i p l => p.mono (m _ l)) N).trans
    ((add_le_add (g N (by omega)) (v N (by omega))).trans (by rw [←add_mul,add_halves]))

/-- The explicit degree-34 subfamily does not require a squarefree order. -/
theorem seventeen_square (r : ℕ) (o : Odd r) (l : 5 ≤ r) :
    families (289*r) 34 ((r:ℝ)^2/40) :=
  abundance (h:=17) (q:=17) (by decide) (by decide) (by decide) (by decide) o l

theorem seventeen_family :
    Typical (fun c n => families (17*n) 34 (c*(↑(17*n):ℝ)^2)) :=
  along_multiples (h:=17) (B:=1) (by decide) (by decide) (by decide)

theorem seventeen_count (r : ℕ) (o : Odd r) (l : 5 ≤ r) :
    families (289*r) 34 (countFormula r) :=
  counted (h:=17) (q:=17) (by decide) (by decide) (by decide) (by decide) o l

theorem order_1445 : families 1445 34 3 := by
  have g := seventeen_count 5 (by decide) (by decide)
  have e : countFormula 5=3 := by
    rw [countFormula, (by decide : Nat.Prime 5).primeFactors, prod_singleton]
    norm_num
  rw [e] at g
  exact g

/-! Finite patterns on any fixed list of increasing odd linear forms. -/

def frequency (P : ℕ → Prop) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ N ≥ B, |(((range N).filter P).card:ℝ)/N - r| ≤ ε

def line (a b i : ℕ) := 2*(a+b*i)+1

theorem Almost.pull {P : ℕ → Prop} (ok : Almost P) (a b : ℕ) (pb : 0 < b) :
    Almost (fun i => P (a+b*i)) := by
  intro ε e
  have hp : (0:ℝ)<↑(a+b:ℕ) := by positivity
  obtain ⟨c,f⟩ := ok (ε/↑(a+b:ℕ)) (div_pos e hp)
  refine ⟨max c 1,fun N hn => ?_⟩
  have n : 0<N := by omega
  have upper := f ((a+b)*N) ((show c≤N by omega).trans
    (Nat.le_mul_of_pos_left _ (by omega)))
  rw [Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hp.ne'] at upper
  refine le_trans ?_ upper
  unfold misses
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun i => a+b*i) ?_ ?_
  · intro i hi
    obtain ⟨s,v⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_range.mpr ?_,v⟩
    rw [add_mul]
    exact add_lt_add_of_le_of_lt (Nat.le_mul_of_pos_right _ n)
      (Nat.mul_lt_mul_of_pos_left (mem_range.mp s) pb)
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left pb (Nat.add_left_cancel eq)

private theorem all_finite {J : Type} (S : Finset J) {G : J → ℕ → Prop}
    (h : ∀ j, Almost (G j)) : Almost (fun i => ∀ j ∈ S, G j i) := by
  induction S using Finset.induction_on with
  | empty =>
    exact Almost.late 0 (fun _ _ => by simp)
  | @insert j S _ ih =>
    simpa only [forall_mem_insert] using (h j).both ih

theorem all_lines {P : ℕ → Prop} (ok : OddAlmost P) {J : Type} [Fintype J]
    (a b : J → ℕ) (pb : ∀ j, 0 < b j) :
    Almost (fun i => ∀ j, P (line (a j) (b j) i)) := by
  have x : Almost (fun i => P (2*i+1)) := ok
  simpa only [mem_univ, forall_true_left] using
    all_finite (univ : Finset J) (G:=fun j i => P (line (a j) (b j) i))
      (fun j => x.pull (a j) (b j) (pb j))

private theorem index_iff (P : ℕ → Prop) (r : ℝ) :
    frequency P r ↔ density (fun n => P (n/2)) r := by
  simp only [frequency,density,oddProportion,show ∀ i : ℕ, (2*i+1)/2=i by intro i; omega]

theorem frequency.congr {P Q : ℕ → Prop} {r : ℝ} (l : frequency P r)
    (g : Almost (fun i => P i ↔ Q i)) : frequency Q r := by
  apply (index_iff Q r).mpr
  apply ((index_iff P r).mp l).congr
  simp only [OddAlmost,show ∀ i : ℕ, (2*i+1)/2=i by intro i; omega]
  intro ε h
  obtain ⟨b,hb⟩ := g ε h
  refine ⟨b,fun N hn => le_trans ?_ (hb N hn)⟩
  unfold misses
  apply le_of_eq
  congr 3

/-- A single period gives the limiting frequency. -/
theorem periodic_frequency {M : ℕ} (m : 0<M) (P : ℕ → Prop)
    (period : ∀ k i, P (k*M+i) ↔ P i) :
    frequency P ((((range M).filter P).card:ℝ) / M) := by
  let C := fun u => ((range u).filter P).card
  have low (u) : C u ≤ u := (card_filter_le ..).trans_eq (card_range _)
  have block' (k r) : C (k*M+r)=C (k*M)+C r := by
    unfold C
    rw [card_filter,sum_range_add,card_filter,card_filter]
    exact congrArg (_+·) (sum_congr rfl (fun i _ => by simp only [period]))
  have blocks' (k) : C (k*M)=k*C M := by
    induction k with
    | zero => simp [C]
    | succ k ih => rw [Nat.succ_mul,block',ih,Nat.succ_mul]
  intro ε he
  obtain ⟨b,hb⟩ := exists_nat_gt ((M:ℝ)/ε)
  refine ⟨b,fun N hn => ?_⟩
  have t := hb.trans_le (show (b:ℝ) ≤ N by exact_mod_cast hn)
  have np : (0:ℝ)<N := lt_trans (by positivity) t
  have mp : (0:ℝ)<M := by positivity
  have z := (div_lt_iff₀' he).mp t
  let k := N/M
  let r := N%M
  have add : N=k*M+r := by rw [mul_comm]; exact (Nat.div_add_mod ..).symm
  have l : r<M := Nat.mod_lt _ m
  have e : (C N:ℝ)*M-N*C M = (C r:ℝ)*M-r*C M := by
    rw [add,block',blocks']
    push_cast
    ring
  change |(C N:ℝ)/N-C M/M| ≤ ε
  rw [div_sub_div _ _ np.ne' mp.ne',abs_div,abs_of_pos (mul_pos np mp),
    div_le_iff₀ (mul_pos np mp),e,← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right z.le mp.le)
  have x : (C r:ℝ)*M≤(M:ℝ)*M := by exact_mod_cast Nat.mul_le_mul_right _ ((low r).trans l.le)
  have y : (r:ℝ)*C M≤(M:ℝ)*M := by exact_mod_cast Nat.mul_le_mul l.le (low M)
  rw [abs_le]
  constructor
  · exact le_trans (neg_le_neg y) (le_sub_iff_add_le'.mpr (by
      rw [add_neg_cancel]
      exact mul_nonneg (Nat.cast_nonneg _) mp.le))
  exact le_trans (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) x

variable {J : Type}

def profileAt (F : ℕ → ℕ → Prop) (D : ℕ) (a b : J → ℕ) (i : ℕ) (j : J) (d : ℕ) : Prop :=
  d ≤ D ∧ F (line (a j) (b j) i) d

private theorem chart_period (D : ℕ) (a b : J → ℕ) (k i : ℕ) :
    profileAt admissible D a b (k*D.factorial+i) = profileAt admissible D a b i := by
  funext j d
  apply propext
  by_cases h : d≤D
  · by_cases z : 0<d
    · obtain ⟨t,e⟩ := Nat.dvd_factorial z h
      have v : line (a j) (b j) (k*D.factorial+i) =
          line (a j) (b j) i + d*(2*b j*k*t) := by
        unfold line
        rw [e]
        ring
      simp only [profileAt,admissible,v,Nat.coprime_add_mul_left_left]
    simp [profileAt,admissible,z]
  simp [profileAt,h]

/-- Any Boolean test of finitely many degree questions along fixed odd linear forms. -/
theorem pattern_law [Fintype J] (D : ℕ) (a b : J → ℕ) (pb : ∀ j, 0 < b j)
    (test : (J → ℕ → Prop) → Prop) :
    frequency (fun i => test (profileAt regularOrder D a b i))
      ((((range D.factorial).filter fun i =>
        test (profileAt admissible D a b i)).card:ℝ) / D.factorial) := by
  apply (periodic_frequency (Nat.factorial_pos D) (fun i => test (profileAt admissible D a b i))
    (fun k i => by rw [chart_period D a b k i])).congr
  have z := subquadratic D 0 0 (fun _ => 0) (by
    exact fun _ _ => ⟨0,fun _ _ => by simp; positivity⟩)
  apply (all_lines z a b pb).mono
  intro i t
  have e : profileAt regularOrder D a b i = profileAt admissible D a b i := by
    funext j d
    apply propext
    by_cases l : d ≤ D
    · simpa only [profileAt,l,true_and] using ((t j).1 d l).1
    simp [profileAt,l]
  rw [e]

private theorem ten {m : ℕ} (o : Odd m) (u : minimumIs (2*m.minFac) m) :
    atMost 10 m ↔ 3 ∣ m ∨ 5 ∣ m := by
  constructor
  · rintro ⟨d,g,h⟩
    have t := u.2 d h
    have f := (Nat.minFac_prime (minimum_order_ne_one o u)).two_le
    have b := Nat.minFac_dvd m
    have := Nat.odd_iff.mp (o.of_dvd_nat b)
    rcases (show m.minFac=3 ∨ m.minFac=5 by omega) with e|e
    · left; rwa [←e]
    right; rwa [←e]
  intro e
  refine ⟨_,?_,u.1⟩
  rcases e with e|e <;> have := Nat.minFac_le_of_dvd (by decide) e <;> omega

/-- The degree events for consecutive odd orders are correlated. -/
theorem adjacent_ten : frequency (fun i => atMost 10 (2*i+1) ∧ atMost 10 (2*i+3)) (2/15) := by
  let P := fun i : ℕ => i%15=1 ∨ i%15=12
  let : DecidablePred P := fun i => Classical.propDecidable (P i)
  have e : ((range 15).filter P).card=2 := by
    have eq : ((range 15).filter P)={1,12} := by
      ext i
      simp only [mem_filter,mem_range,P,mem_insert,mem_singleton]
      omega
    rw [eq]
    decide
  have v := periodic_frequency (M:=15) (by decide) P (fun k i => by unfold P; omega)
  rw [e,Nat.cast_ofNat,Nat.cast_ofNat] at v
  apply v.congr
  have x : Almost (fun i => minimumIs (2*(2*i+1).minFac) (2*i+1)) := minimum_almost
  apply (x.both (x.pull 1 1 (by decide))).mono
  intro i t
  have h := t.2
  rw [show 2*(1+1*i)+1=2*i+3 by omega] at h
  rw [ten ⟨i,rfl⟩ t.1,ten (show Odd (2*i+3) from ⟨i+1,by omega⟩) h]
  unfold P
  omega


end NutDensity
end
