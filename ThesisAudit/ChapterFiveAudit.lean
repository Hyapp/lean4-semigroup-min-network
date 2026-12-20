import ThesisAudit.KClosure
import ThesisAudit.QIntervals
import ThesisAudit.MinNetwork
import ThesisAudit.Separation
namespace ThesisAudit.KernelMeet
open TraceFormula PowerRepair KFamily TauAudit
variable {S : Type u} {m : S → S → S} (B : GreenBase m) (W : TypeA B) (G : Cg m) (hg : Good G) (pg : AllP G)
include pg in
theorem kernel_trigger (C : Cg m) (hi : Incl C (traceStep B W G hg)) (j : Nat) (x y : S)
    (step : C.r (m x (p m y (j+1))) (m x (p m y j))) (xy : G.r x y) : Kernel (traceStep B W G hg) y := by
  let T := traceStep B W G hg
  let D := baseData B W G hg
  let A : Support m := ⟨D.st,D.ist,D.unitR,fun a => (B.left a).choose_spec.2,@B.comm⟩
  have ht := (traceStep_spec B W G hg).1
  have h := (step_transfer B W G hg pg j).1 x y (hi step) xy
  have z := (kernelStep_spec B T ht).2.2 T ht (fun _ => Iff.rfl) h
  exact ⟨_,A.idem y,idempotent_lift T A (fun e u he => (W.moveL u e he).symm) ht z⟩
include pg in
theorem same_kernel_Q (C : Cg m) (hi : Incl C (traceStep B W G hg)) (eq : ∀ x, Kernel C x ↔ Kernel (traceStep B W G hg) x) : ∀ j, Qn G C j :=
  fun j x y h xy => square_of_kernel C ((eq y).mpr (kernel_trigger B W G hg pg C hi j x y h xy))
include pg in
theorem least_all_Q : let C := k (traceStep B W G hg); Good C ∧ (∀ j, Qn G C j) ∧ ∀ V, Good V → (∀ j, Qn G V j) → Incl C V := by
  let a : Node m := ⟨G,hg,pg⟩
  exact ⟨(levels B W a 2).2.good,fun j => (network_Q B W a 0 j).1,fun V hv hq => (network_Q B W a 0 0).2 V hv (hq 0)⟩
include pg in
theorem four_R : let T := traceStep B W G hg; ∀ j, Rn G G j ∧ Rn T G j ∧ Rn (k T) G j ∧ Rn (rMeet G) G j := by
  let T := traceStep B W G hg
  have ht := (traceStep_spec B W G hg).1
  have low : Incl (k T) T := (kernelStep_spec B T ht).2.2 T ht (fun _ => Iff.rfl)
  intro _ j
  have qt := lower_Q B W G hg pg T low (fun {_ _} h => h) j
  exact ⟨self_Rn B W G pg j, arbitrary_Qn_implies_Rn B W T G qt, arbitrary_Qn_implies_Rn B W _ G ((least_all_Q B W G hg pg).2.1 j), (rMeet_spec G).2.1 j⟩
include B W hg in
theorem chain_below (hk : KLaw G) {x y} (h : Chain (Special G) x y) : MixedH (m:=m) x y ∧ (k (traceStep B W G hg)).r x y := by
  let D := baseData B W G hg
  let A : Connection.Base S := ⟨m,D.st,D.pl,B.assoc,@B.comm,D.ist,D.ipl,fun a => (B.left a).choose_spec.2,fun a => (B.right a).choose_spec.2⟩
  have gh : Good (hat G) := (goodClosure_spec (m:=m) (Chain (Special G))).1
  have rel : (hat G).r x y := (goodClosure_spec (m:=m) (Chain (Special G))).2.1 h
  have mixed := (Separation.iff_mixed A (hat G) gh).mp (hat_properties B W G hg hk).1 rel
  exact ⟨mixed,(hat_eq B W G hg hk x y).mp rel⟩
include B W hg in
theorem special_below (hk : KLaw G) {x y} (h : Special G x y) : MixedH (m:=m) x y ∧ (k (traceStep B W G hg)).r x y := chain_below B W G hg hk (.one h)
end ThesisAudit.KernelMeet
