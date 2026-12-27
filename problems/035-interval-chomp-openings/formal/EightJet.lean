import EightJetFast
namespace Interval.Eight.Jet
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 2100000
variable {a j t x y z i n b r d : Nat} {P Q : Board}


theorem Position.loss (ha : 31≤a) (p : Position a j P) : Loss a 8 (trigger a) P := by
  induction v:count P (2*a-1+j) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    refine recursion.mpr ⟨?_,?_⟩
    · obtain ⟨r,w,q⟩:=p.ready
      change ¬(read a P).hit=true;unfold neat at q;rw [q,mainQuiet w];decide
    rintro ⟨x,h,r⟩
    have :=p.lo;have :=p.hi
    have b:=p.bound x h
    have next (step : ∃ y,cut a 8 P x y ∧ Position a j (duo a 8 P x y)) : False := by
      obtain ⟨y,q,t⟩:=step
      have dec:=size_down (Q:=duo a 8 P x y) (fun _ q=>q.1.1) h
        (fun q=>q.1.2 (.inl rfl)) (2*a-1+j) (by omega)
      exact (recursion.mp r).2 ⟨y,q,ih _ (v ▸ dec) t rfl⟩
    by_cases low : x<a+1
    · exact p.small ha low h r
    by_cases med : x<a+5
    · exact next (p.medium ha (by omega) med h)
    rcases b with x0|⟨l,t⟩
    · by_cases e : j=12
      · subst j
        rcases p.phase with y|y
        · exact next (p.lower ha h (by omega) x0 (.inl y))
        exact (recursion.mp r).2 (p.short ha (by omega) x0 h y.1)
      exact next (p.lower ha h (by omega) x0 (.inr (by omega)))
    exact next (p.upper ha h l t)

theorem regular (lo : 31≤a) (o : a%2=1) : Law a :=
  fun {_ _} p=>(p.start lo o).loss lo

theorem readback (lo : 31≤a) (o : a%2=1) (f : Front a 8 (hole (a-12) (a-3)) 0 P)
    (l : 12≤j) (h : j≤a-12)
    (jp : ∀ x,x<a-1 → (P x ↔ (x<a-12 ∨ a-3≤x) ∧ x≠j-1))
    (kp : ∀ x,a-1≤x → x<a+11 → P x)
    (lim : ∀ x,P x → x<a-1+j ∨ 2*a-1+(j-7)≤x ∧ x<2*a-1+j)
    (ek : pop P (a-1) (a-1+j)%2=0)
    (el : pop P (2*a-1+(j-7)) (2*a-1+j)%2=0) :
    Loss a 8 (fun Q=>fire (digits Q 0 11) (digits Q (a-3) 8) (digits Q (a+5) 6)=true) P :=
  regular lo o ⟨f,l,h,jp,kp,lim,ek,el⟩

theorem rejectMissingReplies : batch book countKeys 0 0 32=false := by decide +kernel

#print axioms regular
#print axioms readback
#print axioms rejectMissingReplies

end
end Interval.Eight.Jet

