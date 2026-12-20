namespace ThesisAudit.MatrixUnits
inductive M where | z | i | a | b | c | d deriving DecidableEq
open M
instance (p : M → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (p z ∧ p i ∧ p a ∧ p b ∧ p c ∧ p d)
    ⟨fun ⟨hz,hi,ha,hb,hc,hd⟩ x => by cases x <;> assumption,
     fun h => ⟨h z,h i,h a,h b,h c,h d⟩⟩
-- a,b,c,d denote matrix units 11,12,21,22; adjoin zero and identity.
def mul : M → M → M
| i,x => x | x,i => x
| a,a | b,c => a | a,b | b,d => b
| c,a | d,c => c | c,b | d,d => d | _,_ => z
local infixl:70 " ⋆ " => mul
abbrev idem (x : M) := x ⋆ x = x
def L (x y : M) := ∀ s t : M, (x ⋆ s = x ⋆ t ↔ y ⋆ s = y ⋆ t)
def R (x y : M) := ∀ e : M, idem e → (e ⋆ x = x ↔ e ⋆ y = y)
def star : M → M | b => d | c => a | x => x
def plus : M → M | b => a | c => d | x => x
theorem model : (∀ x y t : M, (x ⋆ y) ⋆ t = x ⋆ (y ⋆ t)) ∧
    (∀ x : M, i ⋆ x = x ∧ x ⋆ i = x) ∧
    (∀ e f : M, idem e → idem f → e ⋆ f = f ⋆ e) ∧
    (∀ x : M, idem (star x) ∧ L x (star x) ∧ idem (plus x) ∧ R x (plus x)) ∧
    (∀ x e : M, idem e → e ⋆ x = x ⋆ star (e ⋆ x) ∧ x ⋆ e = plus (x ⋆ e) ⋆ x) ∧
    (∀ x y t : M, R x y → R (t ⋆ x) (t ⋆ y)) := by
  unfold L R
  decide

theorem failure_at_two : (b ⋆ b) ⋆ b = b ⋆ b ∧ b ⋆ b ≠ b := by decide
-- For the universal congruence, the existential K is witnessed by i for all y.
-- Its universal replacement fails at x=z, y=b, n=1, e=a.
theorem k_gap : (∀ y : M, ∃ e : M, idem e ∧ e ⋆ y = y ⋆ e) ∧
    (z ⋆ (b ⋆ b) = z ⋆ b ∧ idem a ∧ a ⋆ b ≠ b ⋆ a) := by
  constructor
  · intro y; exact ⟨i, rfl, by cases y <;> rfl⟩
  · decide +revert
end ThesisAudit.MatrixUnits
