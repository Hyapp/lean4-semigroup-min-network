import ThesisAudit.KCondition
namespace ThesisAudit.KernelMeet
open TraceFormula
variable {S : Type u} {m : S → S → S}
def MixedH (a b : S) := Lstar m a b ∧ Rtilde m a b
def diagonal (m : S → S → S) : Cg m where
  r := Eq
  iseqv := ⟨Eq.refl,Eq.symm,Eq.trans⟩
  comp := by intro a b c d h k; cases h; cases k; rfl

theorem diagonal_is_least : Good (diagonal m) ∧
    (∀ {a b}, (diagonal m).r a b → MixedH (m:=m) a b) ∧
    ∀ (C : Cg m) {a b}, (diagonal m).r a b → C.r a b := by
  refine ⟨(tests_iff _).mp ⟨fun h => h, fun h => h⟩,?_,?_⟩
  · intro a b h; cases h; exact ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  · intro C a b h; cases h; exact C.iseqv.refl a

-- Upper bound: no goodness assumption on the competing congruence.
theorem le_mu_tests {D : Data S} (H : Laws D)
    (rp : ∀ e x, D.m e e = e → D.pl (D.m e x) = D.m e (D.pl x))
    (C : Cg D.m) (sub : ∀ {a b}, C.r a b → MixedH (m:=D.m) a b)
    {a b} (h : C.r a b) : SameAction D a b := by
  have supports {x y} (hxy : C.r x y) : D.st x = D.st y ∧ D.pl x = D.pl y := by
    obtain ⟨hl,hr⟩ := sub hxy
    have hy := (hl (some (D.st x)) none).mp (D.unitR x)
    have hx := (hl (some (D.st y)) none).mpr (D.unitR y)
    change D.m y (D.st x) = y at hy
    change D.m x (D.st y) = x at hx
    have h1 := (congrArg D.st hx).symm.trans (H.restrictS x (D.ist y))
    have h2 := (congrArg D.st hy).symm.trans (H.restrictS y (D.ist x))
    have h3 := (congrArg D.pl ((hr _ (D.ipl y)).mpr (D.unitL y))).symm.trans (rp _ x (D.ipl y))
    have h4 := (congrArg D.pl ((hr _ (D.ipl x)).mp (D.unitL x))).symm.trans (rp _ y (D.ipl x))
    exact ⟨h1.trans ((H.comm (D.ist x) (D.ist y)).trans h2.symm),h3.trans ((H.comm (D.ipl y) (D.ipl x)).trans h4.symm)⟩
  exact ⟨(supports h).1,(supports h).2,fun e _ => ⟨(supports (C.comp (C.iseqv.refl e) h)).1,(supports (C.comp h (C.iseqv.refl e))).2⟩⟩
end ThesisAudit.KernelMeet
