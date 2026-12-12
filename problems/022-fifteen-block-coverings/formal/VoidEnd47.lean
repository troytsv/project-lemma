import VoidArith47
namespace Stars15.Wide.VoidArith
variable {δ : ℝ} {s a b c d : Tip} {i j k l : ℕ}

/-- A repeat touching a or b forces both side triples tight. Their
common weight equation removes all but the two different endpoints. -/
private theorem crossed (m : Model δ s a b c d i j k l) (hit : 0 < i+j) : False := by
  obtain ⟨floor,few⟩ := from_repeat m hit
  obtain ⟨ca,cb⟩ := m.force few
  have eq : a.w = b.w := by linarith only [ca,cb]
  have non := m.hs.positive m.du
  have ia : i ≠ 0 := by
    intro no
    have row := m.ra
    simp [no] at row
    linarith only [eq,floor,m.ha.isolated m.dn m.du row,
      m.rb,one_step j s.w non (by omega),m.hb.nn,m.du]
  have jb : j ≠ 0 := by
    intro no
    have row := m.rb
    simp [no] at row
    linarith only [eq,floor,m.hb.isolated m.dn m.du row,
      m.ra,one_step i s.w non (by omega),m.ha.nn,m.du]
  have cards := m.size
  obtain ⟨i1,j1,k0,l0⟩ : i=1 ∧ j=1 ∧ k=0 ∧ l=0 := by omega
  have rs := m.rs
  have ra := m.ra
  have rb := m.rb
  have rc := m.rc
  have rd := m.rd
  norm_num [i1,j1,k0,l0] at rs ra rb rc rd
  have cost0 : a.f = 0 := by
    by_contra nz
    have ae : 1 ≤ a.e := Nat.pos_of_ne_zero (fun e => nz (m.ha.clean e))
    have be : 1 ≤ b.e := Nat.pos_of_ne_zero (fun e => nz (by
      linarith only [eq,ra,rb,m.hb.clean e]))
    have chargeA := m.ha.charge m.du 1 ae
    have chargeB := m.hb.charge m.du 1 be
    norm_num at chargeA chargeB
    linarith only [ca,cb,rc,rd,m.hc.nn,m.hd.nn,m.price,chargeA,chargeB,
      m.hs.no_charge m.du,m.hc.no_charge m.du,m.hd.no_charge m.du,m.dn]
  have aw : a.w = 33/4+δ := by linarith only [m.total,ra,cb,cost0]
  have sw : s.w = 21/4-5*δ := by linarith only [aw,ra,cost0]
  have billed : s.e ≠ 0 := by
    intro free
    linarith only [rs,eq,aw,sw,m.dn,m.hs.clean free]
  rcases (show c.e = 0 ∨ d.e = 0 by omega) with clean|clean
  · rcases m.cutC k0 clean with cut|cut <;>
      linarith only [rc,m.hc.clean clean,ca,aw,sw,cut,m.dn]
  · rcases m.cutD l0 clean with cut|cut <;>
      linarith only [rd,m.hd.clean clean,ca,aw,sw,cut,m.dn]

/-- When both contacts hit c or d, the two isolated weights are large.
Even putting both contacts on one endpoint cannot cost more than c+d. -/
private theorem uncrossed (m : Model δ s a b c d i j k l) (no : i+j = 0) : False := by
  have cards := m.size
  have rs := m.rs
  have ra := m.ra
  have rb := m.rb
  have rc := m.rc
  have rd := m.rd
  have zi : i=0 := by omega
  have zj : j=0 := by omega
  norm_num [zi,zj] at rs ra rb
  have a9 := m.ha.isolated m.dn m.du ra
  have b9 := m.hb.isolated m.dn m.du rb
  have upper : (k:ℝ)*c.w + (l:ℝ)*d.w ≤ c.w+d.w := by
    rcases (show k=2 ∧ l=0 ∨ k=1 ∧ l=1 ∨ k=0 ∧ l=2 by omega) with
      ⟨k2,l0⟩|⟨k1,l1⟩|⟨k0,l2⟩
    · norm_num [k2,l0] at rc ⊢
      linarith only [m.du,m.total,m.x,a9,b9,m.ha.cap,m.hb.cap,rc,m.hc.nn]
    · norm_num [k1,l1]
    · norm_num [k0,l2] at rd ⊢
      linarith only [m.du,m.total,m.x,a9,b9,m.ha.cap,m.hb.cap,rd,m.hd.nn]
  have two : 2 ≤ s.e := by
    by_contra! few
    have cost := m.hs.at_most m.du 1 (by omega)
    norm_num at cost
    linarith only [rs,upper,m.total,m.x,a9,b9,m.dn,cost,m.hs.low]
  have charge := m.hs.charge m.du 2 two
  norm_num at charge
  have ae : a.e = 0 := by
    by_contra ne
    have ax := m.ha.charge m.du 1 (Nat.pos_of_ne_zero ne)
    norm_num at ax
    linarith only [m.price,charge,m.hs.low,ax,a9,m.dn,m.hb.no_charge m.du,
      m.hc.no_charge m.du,m.hd.no_charge m.du]
  have be : b.e = 0 := by
    by_contra ne
    have bx := m.hb.charge m.du 1 (Nat.pos_of_ne_zero ne)
    norm_num at bx
    linarith only [m.price,charge,m.hs.low,bx,b9,m.dn,m.ha.no_charge m.du,
      m.hc.no_charge m.du,m.hd.no_charge m.du]
  have three : 3 ≤ s.e := by
    by_contra! few
    have cost := m.hs.at_most m.du 2 (by omega)
    norm_num at cost
    linarith only [rs,upper,m.total,m.x,ra,rb,m.ha.clean ae,m.hb.clean be,m.du,cost,m.hs.low]
  have n := m.count
  have ce := m.hc.clean (by omega)
  have de := m.hd.clean (by omega)
  have adds : (k:ℝ)*s.w+(l:ℝ)*s.w=2*s.w := by
    rw [← add_mul,← Nat.cast_add,show k+l=2 by omega]
    norm_num
  linarith only [rc,rd,ce,de,adds,m.total,ra,rb,m.ha.clean ae,m.hb.clean be,m.dn,m.hs.low]

theorem impossible (m : Model δ s a b c d i j k l) : False := by
  rcases Nat.eq_zero_or_pos (i+j) with a|a
  · exact uncrossed m a
  · exact crossed m a

end Stars15.Wide.VoidArith
