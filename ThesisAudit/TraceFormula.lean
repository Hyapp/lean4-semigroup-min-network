import ThesisAudit.TraceWitness
namespace ThesisAudit.TraceFormula
-- pi is represented on S; all its arguments below are idempotents.
structure Data (S : Type u) where
  m : S → S → S
  st : S → S
  pl : S → S
  pi : S → S → Prop
  ist x : m (st x) (st x) = st x
  ipl x : m (pl x) (pl x) = pl x
  unitR x : m x (st x) = x
  unitL x : m (pl x) x = x
  moveR x e : m e e = e → m (pl (m x e)) x = m x e
  moveL x e : m e e = e → m x (st (m e x)) = m e x
  symm {e f} : pi e f → pi f e
  trans {e f g} : pi e f → pi f g → pi e g
  normalR x {e f} : m e e = e → m f f = f → pi e f → pi (pl (m x e)) (pl (m x f))
  normalL x {e f} : m e e = e → m f f = f → pi e f → pi (st (m e x)) (st (m f x))
variable {S : Type u} (D : Data S)
def Right (a b : S) := D.pi (D.st a) (D.st b) ∧ ∃ e, D.m e e = e ∧ D.pi e (D.st a) ∧ D.m a e = D.m b e
def Left (a b : S) := D.pi (D.pl a) (D.pl b) ∧ ∃ f, D.m f f = f ∧ D.pi f (D.pl a) ∧ D.m f a = D.m f b

theorem witnesses (a b : S) : Right D a b ↔ Left D a b := by
  constructor
  · rintro ⟨hab,e,he,hea,hw⟩
    have ha := D.normalR a he (D.ist a) hea
    have hb := D.normalR b he (D.ist b) (D.trans hea hab)
    rw [D.unitR] at ha hb
    rw [← hw] at hb
    refine ⟨D.trans (D.symm ha) hb, _, D.ipl _, ha, ?_⟩
    exact (D.moveR a e he).trans (hw.trans (by rw [hw]; exact (D.moveR b e he).symm))
  · rintro ⟨hab,f,hf,hfa,hw⟩
    have ha := D.normalL a hf (D.ipl a) hfa
    have hb := D.normalL b hf (D.ipl b) (D.trans hfa hab)
    rw [D.unitL] at ha hb
    rw [← hw] at hb
    refine ⟨D.trans (D.symm ha) hb, _, D.ist _, ha, ?_⟩
    exact (D.moveL a f hf).trans (hw.trans (by rw [hw]; exact (D.moveL b f hf).symm))

-- Lower bound even among ordinary congruences whose trace contains pi.
theorem lower_bound (C : S → S → Prop) (eqv : Equivalence C)
    (mulC : ∀ {a b c d}, C a b → C c d → C (D.m a c) (D.m b d))
    (tr : ∀ {e f}, D.m e e = e → D.m f f = f → D.pi e f → C e f)
    {a b} (h : Right D a b) : C a b := by
  obtain ⟨hab,e,he,hea,hw⟩ := h
  have ha := mulC (eqv.refl a) (eqv.symm (tr he (D.ist a) hea))
  have hb := mulC (eqv.refl b) (tr he (D.ist b) (D.trans hea hab))
  rw [D.unitR, hw] at ha
  rw [D.unitR] at hb
  exact eqv.trans ha hb
-- Instantiate the previous chapter-5 computation with the actual witness relation.
theorem formula_two (G : S → S → Prop) (eqv : Equivalence G)
    (compat : ∀ {a b c d}, G a b → G c d → G (D.m a c) (D.m b d))
    (stars : ∀ {a b}, G a b → G (D.st a) (D.st b))
    (pluses : ∀ {a b}, G a b → G (D.pl a) (D.pl b))
    (trace : ∀ {e f}, D.m e e = e → D.m f f = f → (D.pi e f ↔ G e f))
    (liftId : ∀ y, G (D.m y y) y → G (D.st y) y ∧ G y (D.pl y))
    (assoc : ∀ a b c, D.m (D.m a b) c = D.m a (D.m b c))
    (stab : ∀ w y, D.m w y = w → D.m (D.st w) y = D.st w)
    (p2 : ∀ y, G (D.m (D.m y y) y) (D.m y y) → G (D.m y y) y)
    (y : S) : Right D (D.m (D.m y y) y) (D.m y y) → Right D (D.m y y) y := by
  apply TraceWitness.trace_two D.m D.st D.pl G (Right D) eqv compat stars pluses D.ist liftId
  · exact lower_bound D G eqv compat (fun he hf h => (trace he hf).mp h)
  · rintro a b ⟨hab,e,he,hea,hw⟩
    exact ⟨e,he,(trace he (D.ist b)).mp (D.trans hea hab),hw⟩
  · intro a b f hab hf hfb hw
    apply (witnesses D a b).mpr
    have hp := (trace (D.ipl a) (D.ipl b)).mpr hab
    exact ⟨hp,f,hf,D.trans ((trace hf (D.ipl b)).mpr hfb) (D.symm hp),hw⟩
  · exact assoc
  · exact D.moveR
  · exact stab
  · exact p2
end ThesisAudit.TraceFormula
