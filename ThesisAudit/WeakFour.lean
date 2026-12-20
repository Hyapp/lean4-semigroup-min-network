import ThesisAudit.IdempotentConnection
namespace ThesisAudit.Connection.WeakFour
open TraceFormula
-- Matrix units 0, I, E11, E21. E22 is deliberately not in the semigroup.
inductive X where | zero | one | e | b deriving DecidableEq
open X
instance (P : X → Prop) [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff (P zero ∧ P one ∧ P e ∧ P b)
    ⟨fun ⟨h,i,j,k⟩ x => by cases x <;> assumption,fun h => ⟨h _,h _,h _,h _⟩⟩
instance (P : Option X → Prop) [DecidablePred P] : Decidable (∀ x,P x) :=
  decidable_of_iff (P none ∧ ∀ x : X,P (some x))
    ⟨fun ⟨h,k⟩ v => by cases v <;> first | exact h | apply k,fun h => ⟨h _,fun _ => h _⟩⟩
def mul : X → X → X
  | one,x | x,one => x
  | e,e => e
  | b,e => b
  | _,_ => zero
def st : X → X | b => e | x => x
def pl : X → X | b => one | x => x
def model : Base X where
  m := mul
  st := st
  pl := pl
  assoc := by decide
  comm := by intro x y; revert x y; decide
  si := by decide
  pi' := by decide
  ls := by unfold Lstar; decide
  rs := by unfold Rtilde; decide

theorem weakA : TypeA model := by unfold TypeA alpha beta; decide

theorem not_cc : Rtilde mul b one ∧ ¬ Rtilde mul (mul e b) (mul e one) := by unfold Rtilde; decide

theorem bad_restriction : mul e e = e ∧ pl (mul e b) ≠ mul e (pl b) := by decide

theorem collision : Below model (pl b) zero ∧ Below model (pl b) e ∧ zero ≠ e ∧ alpha model b zero = alpha model b e := by
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,by decide,rfl⟩

theorem not_connected : ¬ ∃ f, Connects model b f := by
  rintro ⟨f,h⟩
  obtain ⟨hz,he,hne,ha⟩ := collision
  exact hne (h.2.2 zero e hz he ((unique_map model h hz).trans (ha.trans (unique_map model h he).symm)))

theorem not_inverse : beta model b (alpha model b e) ≠ e := by decide
end ThesisAudit.Connection.WeakFour
