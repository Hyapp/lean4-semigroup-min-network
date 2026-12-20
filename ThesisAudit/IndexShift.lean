import ThesisAudit.GreenFoundation
namespace ThesisAudit.KernelMeet
open PowerRepair
variable {S : Type u} {m : S → S → S} (G B : Cg m) (asc : ∀ x y z, m (m x y) z = m x (m y z))
include asc in
private theorem slide (x y : S) (j : Nat) : m (m x y) (p m y j) = m x (p m y (j+1)) := by
  induction j with
  | zero => exact asc x y y
  | succ j ih => calc
      _ = m (m (m x y) (p m y j)) y := (asc _ _ _).symm
      _ = m (m x (p m y (j+1))) y := congrArg (fun a => m a y) ih
      _ = _ := asc _ _ _
include asc in
private theorem leftPower (y : S) (j : Nat) : m y (p m y j) = p m y (j+1) := by
  induction j with | zero => rfl | succ j ih => change m y (m (p m y j) y) = _; rw [← asc,ih]; rfl
-- For Q and R only the conclusion differs; neither conclusion contains x or j.
def Rule (out : S → Prop) (j : Nat) := ∀ x y, B.r (m x (p m y (j+1))) (m x (p m y j)) → G.r x y → out y
include asc in
theorem adjacent (out : S → Prop) (sub : Incl B G) (pg : AllP G) (j : Nat) : Rule G B out j ↔ Rule G B out (j+1) := by
  constructor
  · intro rule x y h xy
    have z := G.iseqv.trans (G.iseqv.symm (G.comp xy (G.iseqv.refl _))) (G.iseqv.trans (sub h) (G.comp xy (G.iseqv.refl _)))
    simp only [leftPower asc] at z
    have yy := pg y (j+2) z
    apply rule (m x y) y
    · rw [slide asc,slide asc]; exact h
    · exact G.iseqv.trans (G.comp xy (G.iseqv.refl y)) yy
  · intro rule x y h xy
    apply rule x y _ xy
    have h' := B.comp h (B.iseqv.refl y)
    rw [asc,asc] at h'; exact h'
include asc in
theorem uniform (out : S → Prop) (sub : Incl B G) (pg : AllP G) {j} (h : Rule G B out j) : ∀ i, Rule G B out i := by
  have base (n : Nat) : Rule G B out 0 ↔ Rule G B out n := by
    induction n with | zero => exact Iff.rfl | succ n ih => exact ih.trans (adjacent G B asc out sub pg n)
  exact fun i => (base i).mp ((base j).mpr h)
include asc in
theorem R_fixed_to_all (sub : Incl B G) (pg : AllP G) {j} (h : Rn B G j) : ∀ n, Rn B G n :=
  uniform G B asc (fun y => ∀ e, m e e = e → B.r (m e y) (m y e)) sub pg h
include asc in
theorem Q_fixed_to_all (sub : Incl B G) (pg : AllP G) {j} (h : Qn G B j) : ∀ n, Qn G B n :=
  uniform G B asc (fun y => B.r (m y y) y) sub pg h
end ThesisAudit.KernelMeet
