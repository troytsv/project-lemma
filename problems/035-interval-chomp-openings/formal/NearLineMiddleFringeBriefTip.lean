import NearLineMiddleFringeBriefBase
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem BriefBoard.swap (s : Size a c) (u : BriefBoard a c P) :
    pair a c P (a+(c-2)) (3*a+(c-5)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have p:=(u.row (a+(c-2)) (by omega) (by omega)).mpr (by omega)
  have h : cut a c P (a+(c-2)) (3*a+(c-5)):=⟨u.tip,by unfold D;omega⟩
  let Q:=duo a c P (a+(c-2)) (3*a+(c-5))
  have b (z) (l:a≤z) (r:z<2*a) : Q z ↔ z≠a+(c-1) ∧ z≠a+(c-2) :=by
    unfold Q;rw [duoBefore (by omega) (by omega),u.row _ l r];omega
  have right (z) (l:2*a≤z) (r:z<3*a) : Q z ↔ z<2*a+(c-3) :=by
    unfold Q;rw [duoEq,u.left _ l r];unfold D;omega
  have tail (z) (d:3*a≤z) : Q z ↔ P z ∧ z<3*a+(c-5) :=by
    unfold Q;rw [duoEq];apply and_congr_right;intro t
    have :=u.bound _ t;unfold D;omega
  have g : Loss a c off Q :=by
    refine (Spine.packetFamily s (lowLaw s) (Table.highRule s) (common s).hall
      (Table.shortRule s) (Table.prot s) (Table.origin s)).first (P:=Q) (h:=c-3)
      ⟨duoFrame u.toFrame (by omega) (by omega),by omega,by omega,by omega,
        .inr ⟨c-2,c-1,by omega,by omega,by omega,?_⟩,
        fun _ _=>(b _ (by omega) (by omega)).mpr (by omega),
        fun _ _=>by rw [right _ (by omega) (by omega)];omega,?_,?_,
        fun _ p=>by have :=u.bound _ p.1.1;omega,by intro z h v;omega,
        ⟨3*a,by omega,by omega,rfl,by intro z h v;omega,fun p=>u.none p.1.1,?_⟩⟩
    · intro i v j;rw [b _ (by omega) (by omega)];omega
    · intro i v p;have :=(right _ (by omega) (by omega)).mp p;omega
    · unfold Anchor.far;rw [pop0 (by intro z d v;rw [right _ (by omega) v];omega)]
    intro z d v o;rw [tail _ (by omega),tail _ (by omega)]
    by_cases r:z<3*a+(c-5)
    · rw [u.gap _ d r o];exact and_congr_right (fun _=>by omega)
    exact iff_of_false (fun p=>by have :=p.2;omega) (fun p=>by have :=p.2;omega)
  exact ⟨⟨h,g⟩,survives p (by omega) (by omega),by unfold Q at g;rw [swapped] at g;exact g⟩

#print axioms BriefBoard.swap

end
end NearPass.Index
