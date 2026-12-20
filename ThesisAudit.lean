import ThesisAudit.MainTheorem
import ThesisAudit.OrdinaryMin
import ThesisAudit.Example314
import ThesisAudit.ChapterThreeAudit
import ThesisAudit.ChapterFiveAudit
import ThesisAudit.PartialAction
import ThesisAudit.Separation
import ThesisAudit.SummaryAudit
import ThesisAudit.NineAxioms
import ThesisAudit.GreenRelations
import ThesisAudit.BasicAudit
import ThesisAudit.NewIdempotent
import ThesisAudit.GoodCriterion
import ThesisAudit.QIntervals
import ThesisAudit.KClosure
import ThesisAudit.KFamily
import ThesisAudit.PEquivalence
import ThesisAudit.WeakFour
import ThesisAudit.IdempotentConnection
import ThesisAudit.HClassAudit
import ThesisAudit.CentralPowers
import ThesisAudit.TraceKernelAudit
import ThesisAudit.KernelClosure
import ThesisAudit.TauClosure
import ThesisAudit.NormalKernel
import ThesisAudit.RepresentationAudit
import ThesisAudit.FullIntervalExample
import ThesisAudit.MinNetwork
import ThesisAudit.RInterval
import ThesisAudit.IndexShift
import ThesisAudit.GreenFoundation
import ThesisAudit.FinalR
import ThesisAudit.GammaThree
import ThesisAudit.PullbackR
import ThesisAudit.DownGood
import ThesisAudit.QuotientK
import ThesisAudit.MuGood
import ThesisAudit.MuCongruence
import ThesisAudit.MuOrder
import ThesisAudit.KCondition
import ThesisAudit.QIntegrated
import ThesisAudit.QCondition
import ThesisAudit.KernelPower
import ThesisAudit.KernelMeet
import ThesisAudit.TraceGreen
import ThesisAudit.TraceCongruence
import ThesisAudit.TraceFormula
import ThesisAudit.TraceWitness
import ThesisAudit.PowerRepair
import ThesisAudit.MatrixUnits
namespace ThesisAudit

-- At fixed y, step n stands for the relation between powers n+1 and n.
-- Positive exponents only. No assumptions on the relation are needed.
theorem p_i_literal (step : Nat -> Prop) :
    Exists (fun n : Nat => 0 < n ∧ (step n -> step 1)) :=
  Exists.intro 1 (And.intro (by decide) (fun h => h))

-- A different placement of the existential gives the universal condition.
theorem p_alternative_iff (step : Nat -> Prop) :
    ((Exists (fun n : Nat => 0 < n ∧ step n)) -> step 1) ↔
      (forall n : Nat, 0 < n -> step n -> step 1) := by
  constructor
  · intro h n hn hs
    exact h ⟨n, hn, hs⟩
  · intro h hex
    obtain ⟨n, hn, hs⟩ := hex
    exact h n hn hs

end ThesisAudit

