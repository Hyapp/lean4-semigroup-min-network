import ThesisAudit.MuGood
namespace ThesisAudit.KernelMeet
open PowerRepair TraceFormula
variable {S : Type u} {m : S → S → S} (T G : Cg m)
def Rn (j : Nat) := ∀ x y, T.r (m x (p m y (j+1))) (m x (p m y j)) → G.r x y →
  ∀ e, m e e = e → T.r (m e y) (m y e)
-- K uses only multiplication, so on a quotient we need not postulate support operations.
def KLaw {U : Type u} {op : U → U → U} (B : Cg op) := ∀ x y j,
  op x (p op y (j+1)) = op x (p op y j) → B.r x y → ∀ e, op e e = e → op e y = op y e
theorem kLaw_eq {D : Data S} (B : Cg D.m) : KLaw B ↔ StrongK (D:=D) B := Iff.rfl
variable (sub : ∀ {a b}, T.r a b → G.r a b)
def relDown : Q T → Q T → Prop := Quotient.lift₂ G.r (by
  intro a b c d hac hbd; apply propext; constructor
  · intro h; exact G.iseqv.trans (G.iseqv.symm (sub hac)) (G.iseqv.trans h (sub hbd))
  · intro h; exact G.iseqv.trans (sub hac) (G.iseqv.trans h (G.iseqv.symm (sub hbd))))
def down : Cg (prod T) where
  r := relDown T G sub
  iseqv := by
    constructor
    · intro a; induction a using Quotient.inductionOn with | _ a => exact G.iseqv.refl a
    · intro a b; induction a using Quotient.inductionOn with | _ a =>
        induction b using Quotient.inductionOn with | _ b => exact G.iseqv.symm
    · intro a b c; induction a using Quotient.inductionOn with | _ a =>
        induction b using Quotient.inductionOn with | _ b =>
          induction c using Quotient.inductionOn with | _ c => exact G.iseqv.trans
  comp := by
    intro a b c d; induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
        induction c using Quotient.inductionOn with | _ c =>
          induction d using Quotient.inductionOn with | _ d => exact G.comp
private theorem qp (x : S) (j : Nat) : p (prod T) (Quotient.mk T.toSetoid x) j = q T (p m x j) := by
  induction j with | zero => rfl | succ j ih => simp only [p,ih]; rfl
theorem down_P (hp : AllP G) : AllP (down T G sub) := by
  intro v; induction v using Quotient.inductionOn with | _ y =>
    intro j; rw [qp T y (j+1),qp T y j]; exact hp y j

theorem down_K (A : Support m) (wa : ∀ e x, m e e = e → m e x = m x (A.st (m e x)))
    (ht : Good T) (hr : ∀ j, Rn T G j) : KLaw (down T G sub) := by
  intro v w; induction v using Quotient.inductionOn with | _ x =>
    induction w using Quotient.inductionOn with | _ y =>
      intro j; rw [qp T y (j+1),qp T y j]; intro hxy hG f
      induction f using Quotient.inductionOn with | _ z =>
        intro hz
        have hstar := idempotent_lift T A wa ht (Quotient.exact hz : T.r (m z z) z)
        have hcomm := hr j x y (Quotient.exact hxy) hG (A.st z) (A.idem z)
        exact Quotient.sound (T.iseqv.trans (T.comp hstar (T.iseqv.refl y)) (T.iseqv.trans hcomm (T.comp (T.iseqv.refl y) (T.iseqv.symm hstar))))
end ThesisAudit.KernelMeet
