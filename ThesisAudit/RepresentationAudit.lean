import ThesisAudit.MuCongruence
import ThesisAudit.MatrixUnits
namespace ThesisAudit.RepresentationAudit
open TraceFormula KernelMeet
variable {S : Type u} {D : Data S} (H : Laws D)
-- E is a semilattice, so each Green L/R class inside E is a singleton.
abbrev E (D : Data S) := {e : S // D.m e e = e}
def rho (u : S) (x : E D) : E D := ⟨D.st (D.m x.val u),D.ist _⟩
def lam (u : S) (x : E D) : E D := ⟨D.pl (D.m u x.val),D.ipl _⟩
include H in
theorem rho_mul (u v : S) : rho (D:=D) (D.m u v) = (rho v) ∘ (rho u) := by
  funext x; apply Subtype.ext; exact (congrArg D.st (H.assoc _ _ _)).symm.trans (H.prodS _ _).symm
include H in
theorem lam_mul (u v : S) : lam (D:=D) (D.m u v) = (lam u) ∘ (lam v) := by
  funext x; apply Subtype.ext; exact (congrArg D.pl (H.assoc _ _ _)).trans (H.prodP _ _).symm
-- Equality on E alone also recovers the support tests formerly taken at 1.
include H in
theorem corrected_kernel (rp : ∀ e x, D.m e e = e → D.pl (D.m e x) = D.m e (D.pl x)) (u v : S) :
    (rho (D:=D) u = rho v ∧ lam (D:=D) u = lam v) ↔ SameAction D u v := by
  constructor
  · rintro ⟨r,l⟩
    have left (e) (he : D.m e e = e) := congrArg Subtype.val (congrFun r ⟨e,he⟩)
    have right (e) (he : D.m e e = e) := congrArg Subtype.val (congrFun l ⟨e,he⟩)
    have sdom (x y : S) (h : D.st (D.m (D.pl x) x) = D.st (D.m (D.pl x) y)) : D.st x = D.m (D.st x) (D.st y) := by
      rw [D.unitL] at h
      have z := congrArg D.st (congrArg (D.m (D.pl x)) (D.unitR y))
      rw [← H.assoc,H.restrictS _ (D.ist y),← h] at z; exact z.symm
    have pdom (x y : S) (h : D.pl (D.m x (D.st x)) = D.pl (D.m y (D.st x))) : D.pl x = D.m (D.pl y) (D.pl x) := by
      rw [D.unitR] at h
      have z := congrArg D.pl (congrArg (fun w => D.m w (D.st x)) (D.unitL y))
      dsimp only at z; rw [H.assoc,rp _ _ (D.ipl y),← h] at z; exact z.symm
    have su := sdom u v (left _ (D.ipl u)); have sv := sdom v u (left _ (D.ipl v)).symm
    have pu := pdom u v (right _ (D.ist u)); have pv := pdom v u (right _ (D.ist v)).symm
    exact ⟨su.trans ((H.comm (D.ist u) (D.ist v)).trans sv.symm),pu.trans ((H.comm (D.ipl v) (D.ipl u)).trans pv.symm),fun e he => ⟨left e he,right e he⟩⟩
  · intro h; exact ⟨funext (fun e => Subtype.ext ((h.2.2 e.val e.property).1)),funext (fun e => Subtype.ext ((h.2.2 e.val e.property).2))⟩
namespace FiniteCheck
open MatrixUnits MatrixUnits.M
local infixl:70 " ⋆ " => MatrixUnits.mul
-- The printed lambda duplicates rho. At x=1 its required reversed product fails.
def printed (u x : M) := MatrixUnits.star (x ⋆ u)
theorem printed_fails : printed (b ⋆ c) i = a ∧ printed b (printed c i) = d ∧ a ≠ d := by decide
-- Upper triangular submonoid omits only the reverse arrow c=e21.
abbrev Tri (x : M) := x ≠ c
theorem triangular_closed : (∀ x y : M, Tri x → Tri y → Tri (x ⋆ y)) ∧ (∀ x : M, Tri x → Tri (MatrixUnits.star x) ∧ Tri (MatrixUnits.plus x)) := by decide
-- Compare corrected actions on idempotents belonging to this submonoid.
abbrev equalImage (x y : M) := ∀ e : M, Tri e → e ⋆ e = e →
  MatrixUnits.star (e ⋆ x) = MatrixUnits.star (e ⋆ y) ∧ MatrixUnits.plus (x ⋆ e) = MatrixUnits.plus (y ⋆ e)
theorem no_inner_inverse : ∀ t : M, Tri t → ¬ equalImage ((b ⋆ t) ⋆ b) b := by decide
-- Recompute the Green relations *inside* the submonoid, using its own identity.
abbrev lrel (x y : M) := ∀ s t : M, Tri s → Tri t → (x ⋆ s = x ⋆ t ↔ y ⋆ s = y ⋆ t)
abbrev rrel (x y : M) := ∀ e : M, Tri e → e ⋆ e = e → (e ⋆ x = x ↔ e ⋆ y = y)
set_option synthInstance.maxSize 1024 in
theorem triangular_model : (∀ x : M, Tri x → lrel x (MatrixUnits.star x) ∧ rrel x (MatrixUnits.plus x)) ∧
    (∀ x y t : M, Tri x → Tri y → Tri t → rrel x y → rrel (t ⋆ x) (t ⋆ y)) := by unfold rrel lrel Tri; decide
end FiniteCheck
end ThesisAudit.RepresentationAudit
