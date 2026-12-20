import ThesisAudit.GoodCriterion
namespace ThesisAudit.NewIdempotent
open KernelMeet TraceFormula
-- A n means (0,n), B n means (1,n+1); the separate I is the identity.
inductive X where | I | A (n : Nat) | B (n : Nat)
open X
def deg : X → Nat | I => 0 | A n => n | B n => n+1
def mul : X → X → X
  | I,x => x
  | A n,x => A (n + deg x)
  | B n,x => B (n + deg x)
local infixl:70 " ⋆ " => mul
def tag : X → Nat | I => 0 | A _ => 1 | B _ => 2
private theorem deg_mul (x y : X) : deg (x ⋆ y) = deg x + deg y := by cases x <;> simp [mul,deg] <;> omega
private theorem idem {x} (h : x ⋆ x = x) : x = I ∨ x = A 0 := by
  have k := congrArg deg h; rw [deg_mul] at k
  cases x <;> simp [deg] at * <;> omega
private theorem leftA (n : Nat) : Lstar mul (A n) (A 0) := by
  intro s t; cases s <;> cases t <;> simp [act,mul] <;> omega
private theorem leftB (n : Nat) : Lstar mul (B n) (A 0) := by
  intro s t; cases s <;> cases t <;> simp [act,mul] <;> omega
private theorem sameR (n : Nat) : Rtilde mul (B n) I := by
  intro e he; rcases idem he with rfl|rfl <;> simp [mul]
def base : GreenBase mul where
  assoc := by intro x y z; have k := deg_mul y z; cases x <;> simp [mul,Nat.add_assoc] at * <;> exact k.symm
  comm := by intro x y hx hy; rcases idem hx with rfl|rfl <;> rcases idem hy with rfl|rfl <;> rfl
  left := by
    intro x; cases x with
    | I => exact ⟨I,rfl,fun _ _ => Iff.rfl⟩
    | A n => exact ⟨A 0,rfl,leftA n⟩
    | B n => exact ⟨A 0,rfl,leftB n⟩
  right := by
    intro x; cases x with
    | I => exact ⟨I,rfl,fun _ _ => Iff.rfl⟩
    | A n => exact ⟨A 0,rfl,by intro e he; rcases idem he with rfl|rfl <;> simp [mul,deg]⟩
    | B n => exact ⟨I,rfl,sameR n⟩
  cc := by
    intro x y h z; cases z with
    | I => exact h
    | A n => intro e he; rcases idem he with rfl|rfl <;> simp [mul,deg]
    | B n => intro e he; rcases idem he with rfl|rfl <;> simp [mul,deg]
def C : Cg mul where
  r x y := tag x = tag y
  iseqv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  comp := by intro a b c d h k; cases a <;> cases b <;> simp [mul,tag] at * <;> assumption
private theorem star_I : star base I = I := by
  have h := (base.left I).choose_spec.2
  have u : I ⋆ star base I = I := (h (some _) none).mpr (base.left I).choose_spec.1
  exact u
private theorem star_non {x} (hx : x ≠ I) : star base x = A 0 := by
  rcases idem (x:=star base x) (base.left x).choose_spec.1 with h|h
  · have l : Lstar mul x (star base x) := (base.left x).choose_spec.2
    rw [h] at l
    have z : x ⋆ A 0 = x := by cases x <;> simp [mul,deg] at *
    have bad : A 0 = I := (l (some (A 0)) none).mp z
    contradiction
  · exact h
private theorem plus_test (x : X) : (A 0 ⋆ x = x) ↔ (A 0 ⋆ plus base x = plus base x) := (base.right x).choose_spec.2 (A 0) rfl
private theorem tagfix (x : X) : tag (A 0 ⋆ x) = tag x ↔ A 0 ⋆ x = x := by cases x <;> simp [tag,mul,deg]
theorem passes : PrintedTests base C := by
  constructor
  · intro x s t; by_cases h : x = I
    · rw [h,star_I]
    rw [star_non h]; change (tag (act mul x s) = tag (act mul x t)) ↔ (tag (act mul (A 0) s) = tag (act mul (A 0) t))
    cases x <;> cases s <;> cases t <;> simp [tag,act,mul] at *
  · intro x e he; rcases idem he with rfl|rfl
    · exact ⟨fun _ => rfl,fun _ => rfl⟩
    · exact (tagfix x).trans ((plus_test x).trans (tagfix _).symm)
theorem fails : ¬ Good C := by
  intro h
  have bad : tag (B 0 ⋆ I) = tag I := (((tests_iff C).mpr h).2 (sameR 0) (B 0) rfl).mp rfl
  contradiction
theorem criterion_false : PrintedTests base C ∧ ¬ Good C := ⟨passes,fails⟩
theorem no_lift : C.r (B 0 ⋆ B 0) (B 0) ∧ ¬ Kernel C (B 0) := by
  refine ⟨rfl,?_⟩; rintro ⟨e,he,h⟩; change tag (B 0) = tag e at h; rcases idem he with rfl|rfl <;> contradiction
theorem outside_typeA : ¬ TypeA base := fun w => fails ((printed_iff base w C).mp passes)
end ThesisAudit.NewIdempotent
