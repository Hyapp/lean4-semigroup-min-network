import ThesisAudit.MatrixUnits
import ThesisAudit.KernelMeet
namespace ThesisAudit.SummaryAudit
open MatrixUnits MatrixUnits.M KernelMeet
local infixl:70 " ⋆ " => mul
-- n=2, x=0, y=e12. No assumption relating x to y is made here.
theorem no_cancellation :
    (∀ e, idem e → (z ⋆ b) ⋆ e = e ⋆ (z ⋆ b)) ∧
    z ⋆ (b ⋆ b ⋆ b) = z ⋆ (b ⋆ b) ∧
    MatrixUnits.star (z ⋆ b) ⋆ (b ⋆ b) = MatrixUnits.star (z ⋆ b) ⋆ b ∧ b ⋆ b ≠ b := by decide
-- Last proposed weakening in the outlook, tested at both idempotents equal to 1.
theorem wrong_star : idem i ∧ MatrixUnits.star (b ⋆ i ⋆ i) ≠ MatrixUnits.plus (b ⋆ i) ⋆ MatrixUnits.plus (b ⋆ i) := by decide
-- The actual local condition required to remove the left factor, modulo C.
theorem supported {S : Type u} {m : S → S → S} (C : Cg m)
    (asc : ∀ a b c, m (m a b) c = m a (m b c)) {e y : S}
    (fix : C.r (m e y) y) (step : C.r (m e (m y y)) (m e y)) : C.r (m y y) y := by
  have z := C.comp fix (C.iseqv.refl y); rw [asc] at z
  exact C.iseqv.trans (C.iseqv.symm z) (C.iseqv.trans step fix)
end ThesisAudit.SummaryAudit
