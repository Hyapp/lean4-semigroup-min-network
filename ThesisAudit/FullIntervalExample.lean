import ThesisAudit.MinNetwork
import ThesisAudit.MatrixUnits
namespace ThesisAudit.FullInterval
set_option linter.constructorNameAsVariable false
open KernelMeet TraceFormula
inductive X where | z0 | z1 | one | a | b | c | d deriving DecidableEq
open X
instance (P : X → Prop) [DecidablePred P] : Decidable (∀ x, P x) := decidable_of_iff (P z0 ∧ P z1 ∧ P one ∧ P a ∧ P b ∧ P c ∧ P d)
  ⟨fun ⟨h,i,j,k,l,m,n⟩ x => by cases x <;> assumption,fun h => ⟨h _,h _,h _,h _,h _,h _,h _⟩⟩
instance (P : Option X → Prop) [DecidablePred P] : Decidable (∀ x,P x) := decidable_of_iff (P none ∧ ∀ x : X,P (some x)) ⟨fun ⟨h,k⟩ v => by cases v <;> first | exact h | apply k,fun h => ⟨h _,fun _ => h _⟩⟩
def g : X → Bool | z1 | b | c => true | _ => false
def pr : X → MatrixUnits.M | z0 | z1 => .z | one => .i | a => .a | b => .b | c => .c | d => .d
def mul (x y : X) := match MatrixUnits.mul (pr x) (pr y) with
  | .z => if xor (g x) (g y) then z1 else z0 | .i => one | .a => a | .b => b | .c => c | .d => d
local infixl:70 " ⋆ " => mul
def st : X → X | z1 => z0 | b => d | c => a | x => x
def pl : X → X | z1 => z0 | b => a | c => d | x => x
private theorem su : ∀ x, st x ⋆ st x = st x ∧ Lstar mul x (st x) := by unfold Lstar; decide
private theorem pu : ∀ x, pl x ⋆ pl x = pl x ∧ Rtilde mul x (pl x) := by unfold Rtilde; decide
def base : GreenBase mul where
  assoc := by decide
  comm := by intro e f; revert e f; decide
  left x := ⟨_,(su x).1,(su x).2⟩
  right x := ⟨_,(pu x).1,(pu x).2⟩
  cc := by intro a b; revert a b; unfold Rtilde; decide
private theorem st_eq (x : X) : star base x = st x := by
  have u : ∀ x e, e ⋆ e = e → Lstar mul x e → e = st x := by unfold Lstar; decide
  exact u _ _ (base.left x).choose_spec.1 (base.left x).choose_spec.2
private theorem pl_eq (x : X) : plus base x = pl x := by
  have u : ∀ x e, e ⋆ e = e → Rtilde mul x e → e = pl x := by unfold Rtilde; decide
  exact u _ _ (base.right x).choose_spec.1 (base.right x).choose_spec.2
def wa : TypeA base where
  moveR := by simp only [pl_eq]; decide
  moveL := by simp only [st_eq]; decide
private def byMap {Y : Type} (f : X → Y) (h : ∀ a b c d, f a = f b → f c = f d → f (a ⋆ c) = f (b ⋆ d)) : Cg mul where
  r x y := f x = f y
  iseqv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  comp := h _ _ _ _
def grade := byMap g (by decide)
def forget := byMap pr (by decide)
local instance (x y : X) : Decidable (forget.r x y) := inferInstanceAs (Decidable (pr x = pr y))
theorem forget_good : Good forget := by apply (tests_iff _).mp; unfold Tests Lstar Rtilde; change (∀ a b : X, _ ) ∧ (∀ a b : X, _); decide +revert
abbrev start : Node mul := universal
noncomputable abbrev t := traceStep base wa start.c start.good
private theorem below_grade : Incl t grade := (traceStep_spec base wa start.c start.good).2.2 _ (by
  intro e f he hf; change (g e = g f) ↔ True
  have k : ∀ e f, e ⋆ e = e → f ⋆ f = f → g e = g f := by decide
  exact ⟨fun _ => trivial,fun _ => k _ _ he hf⟩)
private theorem k_le_diag : Incl (k t) (diagonal mul) := by
  apply (kernelStep_spec base t (traceStep_spec base wa start.c start.good).1).2.2 _ (diagonal_is_least.1)
  intro x; constructor
  · rintro ⟨e,he,h⟩; change x = e at h; subst x; exact ⟨e,he,t.iseqv.refl _⟩
  · rintro ⟨e,he,h⟩; have hx : g x = g e := below_grade h
    have test : ∀ x e, g x = g e → e ⋆ e = e → x ⋆ x = x := by decide
    exact ⟨x,test _ _ hx he,rfl⟩
noncomputable abbrev third := (levels base wa start 3).1.c
private theorem three_le : Incl third (k t) := (edges base wa start 2).1

theorem counterexample : Good forget ∧ Incl (k t) forget ∧ Incl third forget ∧ Incl forget start.c ∧ ¬ Qn start.c forget 0 ∧ ¬ Rn forget start.c 0 := by
  have lower : Incl (k t) forget := by intro x y h; have eq : x = y := k_le_diag h; subst y; exact forget.iseqv.refl _
  exact ⟨forget_good,lower,fun {_ _} h => lower (three_le h),fun {_ _} _ => trivial,
    fun h => (by decide : pr (b ⋆ b) ≠ pr b) (h z0 b (by rfl) trivial),
    fun h => (by decide : pr (a ⋆ b) ≠ pr (b ⋆ a)) (h z0 b (by rfl) trivial a rfl)⟩
theorem incomparable : ¬ Incl forget t ∧ ¬ Incl t forget := by
  constructor
  · intro le; exact (by decide : g z0 ≠ g z1) (below_grade (le (x:=z0) (y:=z1) rfl))
  · intro le; have h := ((traceStep_spec base wa start.c start.good).2.1 (e:=a) (f:=d) rfl rfl).mpr trivial
    exact (by decide : pr a ≠ pr d) (le h)
end ThesisAudit.FullInterval
