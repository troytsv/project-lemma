module

public import Lemma027.Action

@[expose] public section

namespace SmallSeven.Machine

def weight (p : Nat) := total (fun j => j * bit p j) 15

theorem improves {a b p} (ab : a < b) (hb : b < 15) (hp : p < 32768)
    (x : p.testBit a = false) (y : p.testBit b = true) :
    weight (change a b p) < weight p := by
  have eq : total (fun j => j * bit (change a b p) j + if j = b then b else 0) 15 =
      total (fun j => j * bit p j + if j = a then a else 0) 15 := by
    apply tExt
    intro j hj
    unfold bit
    rw [changeBit ab hb hp hj]
    by_cases h1 : j = a
    · subst j; simp [flip,x,y,show a ≠ b by omega]
    by_cases h2 : j = b
    · subst j; simp [flip,x,y,h1]
    simp [flip,h1,h2]
  have ha : a < 15 := by omega
  simp only [tAdd,spike,ha,hb,↓reduceIte] at eq
  unfold weight; omega

def Next (n w : Nat) (X : Nat → Nat) : Prop := Good X ∧ Matches X n w ∧ count (X n) = 4

theorem least {P : Nat → Prop} {k} (h : P k) : ∃ m, P m ∧ ∀ j, P j → m ≤ j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases e : ∃ j, j < k ∧ P j
    · obtain ⟨j,hj,u⟩ := e; exact ih j hj u
    exact ⟨k,h,fun j u => Nat.le_of_not_lt (fun hj => e ⟨j,hj,u⟩)⟩

theorem before {w i k} (hi : i < 23) (hk : k < 14)
    (eq : (w ^^^ (w >>> 1)) &&& (stripe <<< k) = 0) :
    (row w i).testBit k = (row w i).testBit (k+1) := by
  have s := (srcCol (a:=k) (i:=i) (j:=k) (by omega) hi (by omega)).mpr rfl
  have t := congrArg (fun x => Nat.testBit x (16*i+k)) eq
  rw [rowBit _ _ (by omega),rowBit _ _ (by omega)]
  rw [Nat.testBit_and,s,Bool.and_true,Nat.testBit_xor,Nat.testBit_shiftRight,
      show 1+(16*i+k)=16*i+(k+1) by omega,Nat.zero_testBit] at t
  cases a : w.testBit (16*i+k) <;> cases b : w.testBit (16*i+(k+1)) <;> simp_all

theorem prefer {X n w} (lt : n < 23) (nx : Next n w X)
    (best : ∀ Y, Next n w Y → weight (X n) ≤ weight (Y n))
    {k} (hk : k ≤ 14) : (ordered w k).testBit (X n) = true := by
  obtain ⟨g,h,small⟩ := nx
  induction k with
  | zero => exact bitAll (g.bound n lt)
  | succ k ih =>
    have h1 : k < 14 := hk
    have h2 : k+1 < 15 := by omega
    specialize ih (by omega)
    rw [ordered]
    split
    next eq =>
      rw [beq_iff_eq] at eq
      refine drop_true.mpr ⟨ih,Bool.eq_false_iff.mpr ?_⟩
      intro bad
      rw [drop_true,bitLane h2 (g.bound n lt),bitLane (by omega) (g.bound n lt)] at bad
      have a : Next n w (fun i => change k (k+1) (X i)) := by
        refine ⟨g.cols (Nat.lt_succ_self _) h2,?_,(changeCount (Nat.lt_succ_self _) h2 (g.bound n lt)).trans small⟩
        intro i hi
        have hip : i < 23 := by omega
        obtain ⟨r,p⟩ := h i hi
        refine ⟨?_,(changeCount (Nat.lt_succ_self _) h2 (g.bound i hip)).trans p⟩
        apply numBits (x:= change k (k+1) (X i)) (rowSmall _ _) (rowSmall _ _)
        intro j hj
        rw [changeBit (Nat.lt_succ_self _) h2 (g.bound i hip) hj,r]
        by_cases u : j = k
        · simp [flip,u,(before hip h1 eq)]
        by_cases v : j = k+1
        · subst j; simp [flip,before hip h1 eq]
        simp [flip,u,v]
      have he : weight (X n) ≤ weight (change k (k+1) (X n)) :=
        best (fun i => change k (k+1) (X i)) a
      have d := improves (Nat.lt_succ_self _) h2 (g.bound n lt) bad.2 bad.1
      exact Nat.not_le_of_lt d he
    exact ih

theorem select {n w} (l : Live n w) (s : Stop n w) :
    ∃ p, (low n w).testBit p = true ∧ Live (n+1) (push n w p) := by
  obtain ⟨hn,X,g,h⟩ := l
  have a : ∃ j, n ≤ j ∧ j < 23 ∧ count (X j) = 4 := by
    by_cases e : ∃ j, n ≤ j ∧ j < 23 ∧ count (X j) = 4
    · exact e
    apply False.elim
    apply noLast g hn h _ s
    intro i hi h2
    have := g.min i h2
    have d : count (X i) ≠ 4 := fun z => e ⟨i,hi,h2,z⟩
    omega
  obtain ⟨j,hj,hj',dj⟩ := a
  have lt : n < 23 := by omega
  have nx : Next n w (fun i => X (flip n j i)) := by
    refine ⟨g.rows lt hj',?_,by simp [flip,dj]⟩
    intro i hi
    simpa only [flip,show i ≠ n by omega,show i ≠ j by omega,↓reduceIte] using h i hi
  obtain ⟨m,⟨Y,nexty,rfl⟩,best⟩ := least (P:= fun z => ∃ Y, Next n w Y ∧ z = weight (Y n))
    (k:=weight (X (flip n j n))) ⟨_,nx,rfl⟩
  have ord := prefer lt nexty (fun Z nextz => best _ ⟨Z,nextz,rfl⟩) (Nat.le_refl 14)
  obtain ⟨gy,hy,dy⟩ := nexty
  exact ⟨Y n,low_allowed gy hn hy (Nat.le_refl _) lt dy ord,extend gy lt hy dy⟩

theorem child {n w p cs} (h : (childSet n w cs).testBit p = true)
    (step : Live (n+1) (push n w p)) : ∃ x ∈ cs, Live (n+1) x.2.2 := by
  induction cs with
  | nil => simp [childSet] at h
  | cons a tail ih =>
    obtain ⟨q,k,y⟩ := a
    rw [childSet] at h
    suffices aux : (childSet n w tail).testBit p = true ∨ (p = q ∧ edge n w q k y = true) by
      rcases aux with hx|⟨rfl,ok⟩
      · obtain ⟨x,mem,t⟩ := ih hx
        exact ⟨x,List.mem_cons_of_mem _ mem,t⟩
      rw [edge, beq_iff_eq] at ok
      exact ⟨_,List.mem_cons_self,ok ▸ step.shuffle 30 k⟩
    split at h
    next ok =>
      rw [Nat.testBit_or, Bool.or_eq_true,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
          decide_eq_true_eq] at h
      exact h.imp_right (fun e => ⟨e.symm,ok⟩)
    exact .inl h

theorem disjoint {n w} (d : Dead n w) : ¬ Live n w := by
  induction d with
  | make n w cs checkPassed stop _ ih =>
    intro real
    obtain ⟨p,mem,L⟩ := select real stop
    rw [check,beq_iff_eq] at checkPassed
    obtain ⟨x,hx,childReal⟩ := child (drop_sub checkPassed mem) L
    exact ih x hx childReal

theorem noRows (d : Dead 0 0) {X} (g : Good X) : False :=
  disjoint d ⟨by decide,X,g,fun i h => False.elim (Nat.not_lt_zero i h)⟩

end SmallSeven.Machine
