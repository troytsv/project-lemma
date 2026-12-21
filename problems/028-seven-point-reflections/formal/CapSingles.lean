import CapSets

namespace Edge38
open Route7 Route38 Seven Finset Reflection019

/-- Any one surviving reflection from the unique minority label exhibits
a three- or four-point pattern. The extra point goes through extension. -/
theorem oneClass {A : Finset ℤ} (h : Threat A) {u : ℤ} (hu : u ∈ A)
    (fu : Full A u u)
    (s0 : proven (extend single0 O O 2)) (s1 : proven (extend single1 O O 2)) : False := by
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (A.erase u).card by
    rw [card_erase_of_mem hu,h.n]; decide)
  obtain ⟨wu,hw⟩ := mem_erase.mp hw
  obtain ⟨i,hi,iu,j,hj,ju,_,eq⟩ := fu w hw wu wu
  have ji : j≠i := by
    intro e
    exact wu (h.ap w hw u hu i hi (by omega))
  have jw : j≠w := by omega
  by_cases same : w=i
  · obtain ⟨r,x,y,z,ru,_,_,hr,e⟩ := fill3 h.n hu hi hj iu.symm ju.symm ji.symm
    have inside : labels single0 u (i-u,x-u,y-u,z-u) = {u,i,j,x,y,z} := by
      ext q
      simp [single0,labels,ev,dot,O,a,b,c,d,times]
      omega
    refine extension s0 (by decide) u (i-u,x-u,y-u,z-u) (x:=r) h ?_ ?_ ?_
    · rw [inside,e]
    · simpa [single0,ev,dot,front,O] using guard_one fu
    · simpa [ev,dot,O,Hit] using fu _ hr ru ru
  · obtain ⟨r,x,y,ru,_,_,_,hr,e⟩ := fill4 h.n hu hi hw hj iu.symm wu.symm ju.symm
      (Ne.symm same) ji.symm jw.symm
    have inside : labels single1 u (i-u,w-u,x-u,y-u) = {u,i,w,j,x,y} := by
      ext q
      simp [single1,labels,ev,dot,O,a,b,c,d,times,plus]
      omega
    refine extension s1 (by decide) u (i-u,w-u,x-u,y-u) (x:=r) h ?_ ?_ ?_
    · rw [inside,e]
    · simpa [single1,ev,dot,front,O] using guard_one fu
    · simpa [ev,dot,O,Hit] using fu _ hr ru ru

private theorem touched {A : Finset ℤ} (h : Threat A)
    {u v z step : ℤ} (hu : u ∈ A) (hv : v ∈ A) (hz : z ∈ A) (ne : u≠v)
    (fu : Full A u v) (fv : Full A v u) (e0 : u=z+step) (e1 : v=z+3*step)
    (s0 : proven (extend double0 a (times 3 a) 3)) : False := by
  obtain ⟨r,x,y,w,ru,rv,_,hr,e⟩ := fill3 h.n hu hv hz ne (by omega) (by omega)
  let p : V := (step,x-z,y-z,w-z)
  have inside : labels double0 z p = {u,v,z,x,y,w} := by
    ext q
    simp [double0,labels,ev,dot,O,a,b,c,d,times,p]
    omega
  have left : ev z p a=u := by simp [ev,a,dot,p,e0]
  have right : ev z p (times 3 a)=v := by simp [ev,a,dot,p,e1,times,Int.mul_comm]
  refine extension s0 (by decide) z p (x:=r) h ?_ ?_ ?_
  · rw [inside,e]
  · change Guard A 3 [ev z p a,ev z p (times 3 a)]
    rw [left,right]
    exact guard_two fu fv
  · rw [left,right]
    exact fu _ hr ru rv

theorem twoFull {A : Finset ℤ} (h : Threat A)
    {u v : ℤ} (hu : u ∈ A) (hv : v ∈ A) (ne : u≠v)
    (fu : Full A u v) (fv : Full A v u) (inter : 1≤(column A u ∩ column A v).card)
    (s0 : proven (extend double0 a (times 3 a) 3))
    (s1 : proven (extend double1 b (plus b (times 2 a)) 3)) : False := by
  obtain ⟨g,hg⟩ := card_pos.mp inter
  obtain ⟨hg,hw⟩ := mem_inter.mp hg
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
  obtain ⟨j,hj,eq⟩ := mem_image.mp hw
  by_cases ih : j=u
  · exact touched (step:=j-i) h hu hv hi ne fu fv (by omega) (by omega) s0
  by_cases jv : i=v
  · exact touched (step:=i-j) h hv hu hj ne.symm fv fu (by omega) (by omega) s0
  have iu : i≠u := by
    intro e
    have := h.ap _ hu _ hj _ hv (by omega)
    omega
  have vj : v≠j := by
    intro e
    have := h.ap _ hu _ hi _ hv (by omega)
    omega
  obtain ⟨r,x,y,ru,rv,_,_,hr,e⟩ :=
    fill4 h.n hu hv hi hj ne iu.symm (Ne.symm ih) (Ne.symm jv) vj (by omega)
  let p : V := (j-i,u-i,x-i,y-i)
  have inside : labels double1 i p = {u,v,i,j,x,y} := by
    ext q
    simp [double1,labels,ev,dot,O,a,b,c,d,plus,times,p]
    omega
  have left : ev i p b=u := by simp [ev,b,dot,p]
  have right : ev i p (plus b (times 2 a))=v := by simp [ev,a,b,dot,p,plus,times]; omega
  refine extension s1 (by decide) i p (x:=r) h ?_ ?_ ?_
  · rw [inside,e]
  · change Guard A 3 [ev i p b,ev i p (plus b (times 2 a))]
    rw [left,right]
    exact guard_two fu fv
  · rw [left,right]
    exact fu _ hr ru rv

end Edge38
