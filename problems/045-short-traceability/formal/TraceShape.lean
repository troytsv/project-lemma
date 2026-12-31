import TraceTwins
import TraceSufficient
import TraceGrowth

/- The two local shapes from the mark estimates. Neither the size of
   the code nor an alphabet bound enters the geometric argument. -/
namespace ShortTrace
set_option autoImplicit false

namespace Shape

variable {n q t : Nat} {C : Code n q} {x y : Word n q} {a b : Fin n}

/-- A twin supplies the two marked cells of x. If y misses both, reserve
    a single exterior place c for its possible exterior mark. A carrier
    at r is private at c. This also works when y has no exterior mark. -/
private theorem missing (H : Setup C t) (hx : x ∈ C) (ab : a ≠ b)
    (tw : Twin C x a b) (hy : y ∈ C) (ya : y a ≠ x a) (yb : y b ≠ x b) :
    Defeat C t x := by
  have thin := H.thin hx ab tw
  obtain ⟨p,hp,px,pa,pb⟩ := tw
  obtain ⟨c,hc,cy⟩ := place H.long (thin y hy)
  have d : [c,a,b].Nodup := by simp [hc.1,hc.2,ab]
  obtain ⟨r,s,ds,coverY⟩ := two_exterior H.long d (H.lim y hy)
  have sep : r ≠ c ∧ r ≠ a ∧ r ≠ b ∧ s ≠ c ∧ s ≠ a ∧ s ≠ b := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at ds
    grind only
  obtain ⟨rc,ra,rb,sc,sa,sb⟩ := sep
  have hr : Outside a b r := ⟨ra,rb⟩
  have yr : ¬ Mark C y r := fun m => rc (cy r hr m)
  have ys : ¬ Mark C y s := fun m => sc (cy s ⟨sa,sb⟩ m)
  have xr : ¬ Mark C x r := private_outside (H.lim x hx)
    (show Mark C x a from ⟨p,hp,px,pa⟩) (show Mark C x b from ⟨p,hp,px,pb⟩) ab hr
  have onlyP : ∀ k, Outside a b k → ¬ Mark C p k :=
    fun _ hk => private_outside (H.lim p hp) (shared hx px pa) (shared hx px pb) ab hk
  obtain ⟨w,hw,wr⟩ := H.rep r
  have onlyW : ∀ k, Outside a b k → Mark C w k → k = r :=
    fun k hk mk => thin w hw k r hk hr mk wr
  have wc : ¬ Mark C w c := fun m => rc (onlyW c hc m).symm
  have wx : w ≠ x := fun e => xr (e ▸ wr)
  have wp : w ≠ p := fun e => onlyP r hr (e ▸ wr)
  have wy : w ≠ y := fun e => yr (e ▸ wr)
  have yx : y ≠ x := fun e => ya (congrFun e a)
  have py : p ≠ y := fun e => ya ((congrFun e.symm a).trans pa)
  have pc := misses hp (Ne.symm wp) wc
  have pr := misses hp py yr
  have ps := misses hp py ys
  have yc := misses hy (Ne.symm wy) wc
  have nwr := misses hw wy yr
  have nws := misses hw wy ys
  let g : Word n q := fun k =>
    if k = r ∨ k = s then y k else if k = c then w k else x k
  have ga : g a = x a := by simp [g,Ne.symm ra,Ne.symm sa,Ne.symm hc.1]
  have gb : g b = x b := by simp [g,Ne.symm rb,Ne.symm sb,Ne.symm hc.2]
  have gc : g c = w c := by simp [g,Ne.symm rc,Ne.symm sc]
  have gr : g r = y r := by simp [g]
  have gs : g s = y s := by simp [g]
  have coverP : ∀ k, Mark C p k → k ∈ [s,r,c,a,b] :=
    covered (a := a) (b := b) (c := c) (P := Mark C p)
      (fun k hk m => False.elim (onlyP k hk m)) (by simp) (by simp) (by simp)
  have coverW : ∀ k, Mark C w k → k ∈ [s,r,c,a,b] :=
    covered onlyW (by simp) (by simp) (by simp)
  refine prescribe H.len H.nd H.rep H.lim hx [s,r,c,a,b] [p,y,w] g ds (Nat.le_refl 5)
    ?_ ?_ ?_ ⟨a,b,ab,by simp,by simp,ga.symm,gb.symm⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with e | e | e <;> subst z
    · exact ⟨hp,px⟩
    · exact ⟨hy,yx⟩
    · exact ⟨hw,wx⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with e | e | e | e | e <;> subst i
    · exact ⟨y,by simp,gs.symm⟩
    · exact ⟨y,by simp,gr.symm⟩
    · exact ⟨w,by simp,gc.symm⟩
    · exact ⟨p,by simp,pa.trans ga.symm⟩
    · exact ⟨p,by simp,pb.trans gb.symm⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with h | h | h <;> subst z
    · refine protected_hits (i := a) (j := b) coverP ?_
      intro i hi e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      grind only
    · refine protected_hits (i := r) (j := s) coverY ?_
      intro i hi e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      grind only
    · by_cases wa : w a = x a
      · have wb : w b ≠ x b :=
          fun e => private_outside (H.lim w hw) (shared hx wx wa) (shared hx wx e) ab hr wr
        refine protected_hits (i := c) (j := a) coverW ?_
        intro i hi e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        grind only
      · refine protected_hits (i := c) (j := b) coverW ?_
        intro i hi e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        grind only

/-- Every word meets every double in a cell, including its letter. -/
theorem Setup.meets (H : Setup C t) (hx : x ∈ C) (ab : a ≠ b)
    (ma : Mark C x a) (mb : Mark C x b) (y : Word n q) (hy : y ∈ C) :
    y a = x a ∨ y b = x b := by
  by_cases ya : y a = x a
  · exact .inl ya
  right
  apply Classical.byContradiction
  intro yb
  exact (missing H hx ab (H.twin hx ab ma mb) hy ya yb).not_traces H.tr

private theorem not_constant (_hx : x ∈ C) (varies : ¬ ConstantAt C a) :
    ∃ y ∈ C, y a ≠ x a := by
  apply Classical.byContradiction
  intro no
  have same (v : Word n q) (hv : v ∈ C) : v a = x a :=
    Classical.byContradiction (fun ne => no ⟨v,hv,ne⟩)
  exact varies (fun v hv w hw => (same v hv).trans (same w hw).symm)

/-- Two words missing opposite cells each have at most one exterior
    mark. A repeated letter away from both forces one of them to have
    a mark there too. The two possible exterior marks may coincide. -/
theorem Setup.constant (H : Setup C t) (hx : x ∈ C) (ab : a ≠ b)
    (ma : Mark C x a) (mb : Mark C x b) : ConstantAt C a ∨ ConstantAt C b := by
  by_cases ca : ConstantAt C a
  · exact .inl ca
  right
  apply Classical.byContradiction
  intro cb
  obtain ⟨u,hu,ub⟩ := not_constant hx cb
  obtain ⟨v,hv,va⟩ := not_constant hx ca
  have thin := H.thin hx ab (H.twin hx ab ma mb)
  obtain ⟨p,_,cu⟩ := place H.long (thin u hu)
  obtain ⟨l,_,cv⟩ := place H.long (thin v hv)
  obtain ⟨r,hr⟩ := away H.long [p,l,a,b] (Nat.le_refl 4)
  have ra : r ≠ a := fun e => hr (by simp [e])
  have rb : r ≠ b := fun e => hr (by simp [e])
  have noU : ¬ Mark C u r := fun m =>
    hr (List.mem_cons.mpr (.inl (cu r ⟨ra,rb⟩ m)))
  have noV : ¬ Mark C v r := fun m =>
    hr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (cv r ⟨ra,rb⟩ m)))))
  obtain ⟨z,hz,mr⟩ := H.rep r
  have zx : z ≠ x :=
    fun e => private_outside (H.lim x hx) ma mb ab ⟨ra,rb⟩ (e ▸ mr)
  rcases H.meets hx ab ma mb z hz with za | zb
  · have vz : v ≠ z := fun e => va ((congrFun e a).trans za)
    have vr := (H.meets hz (Ne.symm ra) (shared hx zx za) mr v hv).resolve_left
      (fun e => va (e.trans za))
    exact noV (shared hz vz vr)
  · have uz : u ≠ z := fun e => ub ((congrFun e b).trans zb)
    have ur := (H.meets hz (Ne.symm rb) (shared hx zx zb) mr u hu).resolve_left
      (fun e => ub (e.trans zb))
    exact noU (shared hz uz ur)

theorem Setup.off (H : Setup C t) (ca : ConstantAt C a) : SingleOff C a := by
  intro y hy i j ia ja mi mj
  obtain ⟨z,hz,mz⟩ := H.rep a
  have ma : Mark C y a := by
    by_cases e : y = z
    · exact e.symm ▸ mz
    · exact shared hz e (ca y hy z hz)
  exact beside (H.lim y hy) ma ia ja mi mj

theorem Setup.conclusion (H : Setup C t) :
    Single C ∨ ∃ i, ConstantAt C i ∧ SingleOff C i := by
  by_cases double : ∃ y ∈ C, ∃ i j, i ≠ j ∧ Mark C y i ∧ Mark C y j
  · obtain ⟨y,hy,i,j,ij,mi,mj⟩ := double
    rcases H.constant hy ij mi mj with ci | cj
    · exact .inr ⟨i,ci,H.off ci⟩
    · exact .inr ⟨j,cj,H.off cj⟩
  · left
    intro y hy i j mi mj
    exact Classical.byContradiction (fun ij => double ⟨y,hy,i,j,ij,mi,mj⟩)

end Shape

theorem firstShape : FirstShape := by
  intro t q ht hq C nd rep
  exact ⟨firstMarks t q ht hq C nd rep,firstSuff t q ht hq C nd⟩

theorem secondShape : SecondShape := by
  intro t q ht hq C nd rep
  refine ⟨?_,secondSuff t q ht hq C nd⟩
  intro tr
  have H : Shape.Setup C t := ⟨rfl,ht,nd,rep,secondMarks t q ht hq C nd rep tr,tr⟩
  exact H.conclusion

end ShortTrace
