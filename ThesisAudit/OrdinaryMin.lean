import ThesisAudit.Example314
import ThesisAudit.PEquivalence
namespace ThesisAudit.Example314
open KernelMeet TraceFormula X
local infixl:70 " ⋆ " => mul
theorem small_Q (j : Nat) : Qn U.c small j := fun _ y _ _ => square_of_kernel small (small_least.1 y)
theorem small_R (j : Nat) : Rn small U.c j := arbitrary_Qn_implies_Rn base wa small U.c (small_Q j)
theorem ordinary_R_least (V : Cg mul) (hr : ∀ j, Rn V U.c j) : Incl small V := by
  have cz : V.r c z := hr 0 z c (V.iseqv.refl z) trivial a rfl
  apply small_least.2 V
  intro x; cases x with
  | c => exact ⟨z,rfl,cz⟩
  | _ => exact ⟨_,rfl,V.iseqv.refl _⟩
theorem ordinary_Q_least (V : Cg mul) (hq : ∀ j, Qn U.c V j) : Incl small V :=
  ordinary_R_least V (fun j => arbitrary_Qn_implies_Rn base wa V U.c (hq j))
theorem good_forces_total (V : Cg mul) (hv : Good V) (hr : ∀ j, Rn V U.c j) : Incl U.c V := by
  have cz : V.r c z := hr 0 z c (V.iseqv.refl z) trivial a rfl
  have rel : Lstar mul c d := by unfold Lstar; decide
  have zd : V.r z d := (((tests_iff V).mpr hv).1 rel (some a) (some d)).mp (V.iseqv.symm cz)
  have R : Rtilde mul c a := by unfold Rtilde; decide
  have za : V.r z a := (((tests_iff V).mpr hv).2 R z (V.iseqv.refl z)).mp (V.iseqv.symm cz)
  have all (x : X) : V.r z x := by cases x with | z => exact V.iseqv.refl z | a => exact za | d => exact zd | c => exact V.iseqv.symm cz
  intro x y _; exact V.iseqv.trans (V.iseqv.symm (all x)) (all y)
theorem strict_gap : ¬ Good small ∧ ¬ Incl (levels base wa U 2).2.c small ∧ ¬ Incl (levels base wa U 3).1.c small := by
  have proper : ¬ Incl U.c small := fun h => (by decide : z ≠ d) ((h (x:=z) (y:=d) trivial).2.mpr rfl)
  have q2 := fun j => (network_Q base wa U 0 j).1
  have two := good_forces_total _ (levels base wa U 2).2.good (fun j => arbitrary_Qn_implies_Rn base wa _ U.c (q2 j))
  have three := good_forces_total _ (levels base wa U 3).1.good (network_R base wa U 0).1
  exact ⟨fun h => proper (good_forces_total small h small_R),fun h => proper (fun {_ _} k => h (two k)),fun h => proper (fun {_ _} k => h (three k))⟩
end ThesisAudit.Example314
