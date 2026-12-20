import ThesisAudit.PowerRepair
namespace ThesisAudit.TraceWitness
variable {S : Type u} (mul : S → S → S) (star plus : S → S)
local infixl:70 " ⋆ " => mul
abbrev Idem (x : S) := x ⋆ x = x
-- The second premise is the right-stabilizer consequence of L* (use 1 in S¹).
theorem witness (assoc : ∀ a b c, (a ⋆ b) ⋆ c = a ⋆ (b ⋆ c))
    (wa : ∀ a e, Idem mul e → plus (a ⋆ e) ⋆ a = a ⋆ e)
    (stab : ∀ w y, w ⋆ y = w → star w ⋆ y = star w)
    (y e : S) (he : Idem mul e) (h : ((y ⋆ y) ⋆ y) ⋆ e = (y ⋆ y) ⋆ e) :
    star ((y ⋆ y) ⋆ e) ⋆ y = star ((y ⋆ y) ⋆ e) := by
  apply stab
  have h2 := wa (y ⋆ y) e he
  have h3 := wa ((y ⋆ y) ⋆ y) e he
  rw [h] at h3
  calc
    ((y ⋆ y) ⋆ e) ⋆ y = (plus ((y ⋆ y) ⋆ e) ⋆ (y ⋆ y)) ⋆ y := congrArg (· ⋆ y) h2.symm
    _ = _ := (assoc _ _ _).trans h3

-- G is gamma; T is gamma_t. Use the two trace formulas in opposite directions.
theorem trace_two (G T : S → S → Prop) (eqv : Equivalence G)
    (compat : ∀ {a b c d}, G a b → G c d → G (a ⋆ c) (b ⋆ d))
    (stars : ∀ {a b}, G a b → G (star a) (star b))
    (pluses : ∀ {a b}, G a b → G (plus a) (plus b))
    (idemStar : ∀ a, Idem mul (star a))
    (liftId : ∀ y, G (y ⋆ y) y → G (star y) y ∧ G y (plus y))
    (sub : ∀ {a b}, T a b → G a b)
    (rightW : ∀ {a b}, T a b → ∃ e, Idem mul e ∧ G e (star b) ∧ a ⋆ e = b ⋆ e)
    (leftW : ∀ {a b f}, G (plus a) (plus b) → Idem mul f → G f (plus b) → f ⋆ a = f ⋆ b → T a b)
    (assoc : ∀ a b c, (a ⋆ b) ⋆ c = a ⋆ (b ⋆ c))
    (wa : ∀ a e, Idem mul e → plus (a ⋆ e) ⋆ a = a ⋆ e)
    (stab : ∀ w y, w ⋆ y = w → star w ⋆ y = star w)
    (p2 : ∀ y, G ((y ⋆ y) ⋆ y) (y ⋆ y) → G (y ⋆ y) y)
    (y : S) (ht : T ((y ⋆ y) ⋆ y) (y ⋆ y)) : T (y ⋆ y) y := by
  have hy := p2 y (sub ht)
  obtain ⟨e, he, heg, hw⟩ := rightW ht
  obtain ⟨hs, hp⟩ := liftId y hy
  have hey := eqv.trans heg (eqv.trans (stars hy) hs)
  have hwy := eqv.trans (compat hy hey) hy
  have hf := witness mul star plus assoc wa stab y e he hw
  apply leftW (pluses hy) (idemStar ((y ⋆ y) ⋆ e)) (eqv.trans (stars hwy) (eqv.trans hs hp))
  rw [← assoc, hf]; exact hf
end ThesisAudit.TraceWitness
