import ThesisAudit.GreenFoundation
namespace ThesisAudit.KernelMeet
open PowerRepair
variable {S : Type u} {m : S → S → S} (B : GreenBase m) (W : TypeA B) (C : Cg m) (hc : Good C)
local infixl:70 " ⋆ " => m
-- j encodes n=j+1. The existential versions below use j+1, i.e. n>=2.
def Stable (j : Nat) (x : S) := C.r (p m x (j+1)) (p m x j)
def SquareTest (j : Nat) := ∀ x, Stable C j x → C.r (m x x) x
def CommTest (j : Nat) := ∀ x, Stable C j x → ∀ e, m e e = e → C.r (m e x) (m x e)
include B in
private theorem front (x : S) (j : Nat) : x ⋆ p m x j = p m x (j+1) := by
  induction j with | zero => rfl | succ j ih => change x ⋆ (p m x j ⋆ x) = _; rw [← B.assoc,ih]; rfl
include B hc in
theorem comm_implies_square (x : S) (comm : ∀ e, e ⋆ e = e → C.r (e ⋆ x) (x ⋆ e)) (j : Nat) (h : Stable C j x) : C.r (x ⋆ x) x := by
  have si : star B x ⋆ star B x = star B x := (B.left x).choose_spec.1
  have ls : TraceFormula.Lstar m x (star B x) := (B.left x).choose_spec.2
  have ur : x ⋆ star B x = x := (ls (some _) none).mpr si
  have fix (i : Nat) : C.r (star B x ⋆ p m x i) (p m x i) := by
    induction i with
    | zero => have z := comm _ si; rw [ur] at z; exact z
    | succ i ih => change C.r (star B x ⋆ (p m x i ⋆ x)) (p m x i ⋆ x); rw [← B.assoc]; exact C.comp ih (C.iseqv.refl x)
  induction j with
  | zero => exact h
  | succ i ih =>
    apply ih
    have z : C.r (x ⋆ p m x (i+1)) (x ⋆ p m x i) := by rw [front B,front B]; exact h
    have k := (((tests_iff C).mpr hc).1 ls (some (p m x (i+1))) (some (p m x i))).mp z
    exact C.iseqv.trans (C.iseqv.symm (fix (i+1))) (C.iseqv.trans k (fix i))
include B W hc in
theorem square_comm (j : Nat) : SquareTest C j ↔ CommTest C j := by
  constructor
  · intro test x h e he
    let D := baseData B W C hc
    let A : Support m := ⟨D.st,D.ist,D.unitR,fun a => (B.left a).choose_spec.2,@B.comm⟩
    have hx := idempotent_lift C A (fun f a hf => (W.moveL a f hf).symm) hc (test x h)
    have k := C.comp (C.iseqv.refl e) hx
    rw [B.comm he (A.idem x)] at k
    exact C.iseqv.trans k (C.comp (C.iseqv.symm hx) (C.iseqv.refl e))
  · intro test x h; exact comm_implies_square B C hc x (test x h) j h
include B in
theorem uniform_square (j : Nat) (test : SquareTest C (j+1)) : AllP C := by
  have qa : ∀ a b c, prod C (prod C a b) c = prod C a (prod C b c) := by
    intro a b c; induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
        induction c using Quotient.inductionOn with | _ c => exact congrArg (q C) (B.assoc a b c)
  have pw (x : S) (k : Nat) : p (prod C) (Quotient.mk C.toSetoid x) k = q C (p m x k) := by
    induction k with | zero => rfl | succ k ih => simp only [p,ih]; rfl
  have qt : ∀ z, p (prod C) z (j+2) = p (prod C) z (j+1) → prod C z z = z := by
    intro z; induction z using Quotient.inductionOn with | _ x =>
      rw [pw,pw]; intro h; exact Quotient.sound (test x (Quotient.exact h))
  intro x k h; apply Quotient.exact
  apply all_of_uniform (prod C) qa j qt (Quotient.mk C.toSetoid x) k
  rw [pw,pw]; exact Quotient.sound h
include B W hc in
theorem four_repaired : ((∃ j, SquareTest C (j+1)) ↔ AllP C) ∧
    ((∃ j, CommTest C (j+1)) ↔ AllP C) ∧ ((∀ j, CommTest C j) ↔ AllP C) := by
  have eq := square_comm B W C hc
  exact ⟨⟨fun ⟨j,h⟩ => uniform_square B C j h,fun h => ⟨0,fun x => h x 1⟩⟩,
    ⟨fun ⟨j,h⟩ => uniform_square B C j ((eq _).mpr h),fun h => ⟨0,(eq _).mp (fun x => h x 1)⟩⟩,
    ⟨fun h x j => (eq j).mpr (h j) x, fun h j => (eq j).mp (fun x => h x j)⟩⟩
-- The offset j+2 makes the premise exactly the one tested at x=y.
include B hc in
theorem Rn_implies_P (G : Cg m) {j} (hr : Rn C G j) : AllP C := by
  apply uniform_square B C j; intro y h
  have hxy : C.r (y ⋆ p m y (j+1)) (y ⋆ p m y j) := by rw [front B,front B]; exact h
  exact comm_implies_square B C hc y (hr y y hxy (G.iseqv.refl y)) (j+1) h
include B in
theorem Qn_implies_P (G : Cg m) {j} (hq : Qn G C j) : AllP C := by
  apply uniform_square B C j; intro y h
  exact hq y y (by rw [front B,front B]; exact h) (G.iseqv.refl y)
include B W hc in
theorem good_Qn_implies_Rn (G : Cg m) {j} (hq : Qn G C j) : Rn C G j := by
  intro x y h e
  exact (square_comm B W C hc 0).mp (fun _ k => k) y (hq x y h e)
-- No lifting of idempotents: ey and ye are both related to y e y.
include B W in
theorem sandwich_comm {y e : S} (hy : C.r (y ⋆ y) y) (he : e ⋆ e = e) : C.r (e ⋆ y) (y ⋆ e) := by
  have l := C.comp hy (C.iseqv.refl (star B (e ⋆ y)))
  rw [B.assoc,W.moveL y e he] at l
  have r := C.comp (C.iseqv.refl (plus B (y ⋆ e))) hy
  rw [← B.assoc,W.moveR y e he,B.assoc] at r
  exact C.iseqv.trans (C.iseqv.symm l) r
include B W in
theorem arbitrary_Qn_implies_Rn (G : Cg m) {j} (hq : Qn G C j) : Rn C G j := by
  intro x y h xy e he
  exact sandwich_comm B W C (hq x y h xy) he
-- gamma itself satisfies Q and R; no quotient structure needed.
include B in
theorem self_Qn (pg : AllP C) (j : Nat) : Qn C C j := by
  intro x y h xy
  have step := C.iseqv.trans (C.iseqv.symm (C.comp xy (C.iseqv.refl _))) (C.iseqv.trans h (C.comp xy (C.iseqv.refl _)))
  rw [front B,front B] at step
  exact pg y (j+1) step
include B W in
theorem self_Rn (pg : AllP C) (j : Nat) : Rn C C j := arbitrary_Qn_implies_Rn B W C C (self_Qn B C pg j)
end ThesisAudit.KernelMeet
