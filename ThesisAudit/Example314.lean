import ThesisAudit.KernelClosure
import ThesisAudit.MinNetwork
namespace ThesisAudit.Example314
open KernelMeet TraceFormula TauAudit
inductive X where | z | a | d | c deriving DecidableEq
open X
instance (P : X → Prop) [DecidablePred P] : Decidable (∀ x, P x) := decidable_of_iff (P z ∧ P a ∧ P d ∧ P c) ⟨fun ⟨h,i,j,k⟩ x => by cases x <;> assumption,fun h => ⟨h _,h _,h _,h _⟩⟩
instance (P : Option X → Prop) [DecidablePred P] : Decidable (∀ x,P x) := decidable_of_iff (P none ∧ ∀ x : X,P (some x)) ⟨fun ⟨h,k⟩ v => by cases v <;> first | exact h | apply k,fun h => ⟨h _,fun _ => h _⟩⟩
def mul : X → X → X | a,a => a | d,d => d | a,c | c,d => c | _,_ => z
local infixl:70 " ⋆ " => mul
def st : X → X | c => d | x => x
def pl : X → X | c => a | x => x
def base : GreenBase mul where
  assoc := by decide
  comm := by intro x y; revert x y; decide
  left x := ⟨st x,(by decide : ∀ u, st u ⋆ st u = st u) x,(by unfold Lstar; decide : ∀ u, Lstar mul u (st u)) x⟩
  right x := ⟨pl x,(by decide : ∀ u, pl u ⋆ pl u = pl u) x,(by unfold Rtilde; decide : ∀ u, Rtilde mul u (pl u)) x⟩
  cc := by intro x y; revert x y; unfold Rtilde; decide
private theorem ps (x : X) : plus base x = pl x := by
  have t : ∀ u v, v ⋆ v = v → Rtilde mul u v → v = pl u := by unfold Rtilde; decide
  exact t _ _ (base.right x).choose_spec.1 (base.right x).choose_spec.2
private theorem ss (x : X) : star base x = st x := by
  have t : ∀ u v, v ⋆ v = v → Lstar mul u v → v = st u := by unfold Lstar; decide
  exact t _ _ (base.left x).choose_spec.1 (base.left x).choose_spec.2
def wa : TypeA base where
  moveR := by simp only [ps]; decide
  moveL := by simp only [ss]; decide
abbrev U : Node mul := universal
noncomputable abbrev L := kernelLambda base wa U.c U.good
def split (e : X) (h : ∀ x y u v, (x = e ↔ y = e) → (u = e ↔ v = e) → (x ⋆ u = e ↔ y ⋆ v = e)) : Cg mul where
  r x y := x = e ↔ y = e
  iseqv := ⟨fun _ => Iff.rfl,Iff.symm,Iff.trans⟩
  comp := h _ _ _ _
def rightPart := split d (by decide)
def leftPart := split a (by decide)
private theorem le : Incl L rightPart := by
  apply generated_min; intro x y h
  cases h with | gen l r u v _ _ eq =>
    change plus base u = plus base v at eq; rw [ps,ps] at eq
    have check : ∀ (i j : Option X) (s t : X), pl s = pl t → (ctx mul i j s = d ↔ ctx mul i j t = d) := by decide
    exact check l r u v eq
private theorem ca : L.r c a := by
  let D := baseData base wa U.c U.good
  have eq : D.pl c = D.pl a := by change plus base c = plus base a; rw [ps,ps]; rfl
  exact Chain.one (Tau.gen (D:=D) (N:=Kernel U.c) none none c a ⟨z,rfl,trivial⟩ ⟨z,rfl,trivial⟩ eq)
theorem not_good : ¬ Good L := by
  intro h
  have cz : L.r c z := L.comp ca (L.iseqv.refl d)
  have rel : Lstar mul c d := by unfold Lstar; decide
  have bad : L.r z d := (((tests_iff L).mpr h).1 rel (some a) (some d)).mp (L.iseqv.symm cz)
  exact (by decide : z ≠ d) ((le bad).mpr rfl)

theorem not_least_ordinary : (∀ x, Kernel leftPart x ↔ Kernel U.c x) ∧ ¬ Incl L leftPart := by
  constructor
  · intro x; exact ⟨fun _ => ⟨z,rfl,trivial⟩,fun _ => ⟨st x,(by decide : ∀ u, st u ⋆ st u = st u) x,(by decide : ∀ u, u = a ↔ st u = a) x⟩⟩
  · intro h; exact (by decide : c ≠ a) ((h ca).mpr rfl)
-- Collapsing only c and z already gives a common smaller full-kernel congruence.
def small : Cg mul where
  r x y := (x = a ↔ y = a) ∧ (x = d ↔ y = d)
  iseqv := ⟨fun _ => ⟨Iff.rfl,Iff.rfl⟩,fun h => ⟨h.1.symm,h.2.symm⟩,fun h k => ⟨h.1.trans k.1,h.2.trans k.2⟩⟩
  comp := fun h k => ⟨leftPart.comp h.1 k.1,rightPart.comp h.2 k.2⟩
theorem small_least : (∀ x, Kernel small x) ∧ ∀ V : Cg mul, (∀ x, Kernel V x) → Incl small V := by
  constructor
  · intro x; cases x with
    | c => exact ⟨z,rfl,by change (c = a ↔ z = a) ∧ (c = d ↔ z = d); decide⟩
    | _ => exact ⟨_,rfl,small.iseqv.refl _⟩
  · intro V h x y xy
    have cz : V.r c z := (square_of_kernel V (h c) |> V.iseqv.symm)
    have cases' : ∀ u v, ((u = a ↔ v = a) ∧ (u = d ↔ v = d)) → u = v ∨ (u = c ∧ v = z) ∨ (u = z ∧ v = c) := by decide
    rcases cases' x y xy with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact V.iseqv.refl _
    · exact cz
    · exact V.iseqv.symm cz
end ThesisAudit.Example314
