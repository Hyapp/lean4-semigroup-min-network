import ThesisAudit.MatrixUnits
import ThesisAudit.IdempotentConnection
import ThesisAudit.MuGood
import ThesisAudit.PullbackR
namespace ThesisAudit.Separation
open KernelMeet TraceFormula Connection
variable {S : Type u} (B : Base S) (C : Cg B.m)
local infixl:70 " ⋆ " => B.m
-- Both directions use only weak adequacy, without the congruence condition.
theorem supports (hc : Good C) {x y} (h : C.r x y) : C.r (B.st x) (B.st y) ∧ C.r (B.pl x) (B.pl y) := by
  have u (z) : z ⋆ B.st z = z := (B.ls z (some _) none).mpr (B.si z)
  have v (z) : B.pl z ⋆ z = z := (B.rs z _ (B.pi' z)).mpr (B.pi' z)
  let A : Support B.m := ⟨B.st,B.si,u,B.ls,@B.comm⟩
  have fix {a b} (hab : C.r a b) : C.r (B.pl b ⋆ B.pl a) (B.pl a) := by
    have z := C.comp (C.iseqv.refl (B.pl b)) hab; rw [v] at z
    exact (((tests_iff C).mpr hc).2 (B.rs a) (B.pl b) (by rw [B.pi']; exact C.iseqv.refl _)).mp (C.iseqv.trans z (C.iseqv.symm hab))
  have z := fix (C.iseqv.symm h); rw [B.comm (B.pi' x) (B.pi' y)] at z
  exact ⟨star_compat C A hc h,C.iseqv.trans (C.iseqv.symm (fix h)) z⟩

theorem iff_mixed (hc : Good C) : Sep (C:=C) ↔ ∀ {a b}, C.r a b → MixedH (m:=B.m) a b := by
  constructor
  · intro sep a b h
    obtain ⟨s,p⟩ := supports B C hc h
    have hs := sep (B.si _) (B.si _) s
    have hp := sep (B.pi' _) (B.pi' _) p
    exact ⟨fun x y => (B.ls a x y).trans (by rw [hs]; exact (B.ls b x y).symm),
      fun e he => (B.rs a e he).trans (by rw [hp]; exact (B.rs b e he).symm)⟩
  · intro sub e f he hf h
    have r := (sub h).2
    exact ((r f hf).mpr hf).symm.trans ((B.comm hf he).trans ((r e he).mp he))

theorem unique_idempotents {a e f} (he : e ⋆ e = e) (hf : f ⋆ f = f) :
    (Lstar B.m a e → Lstar B.m a f → e = f) ∧ (Rtilde B.m a e → Rtilde B.m a f → e = f) := by
  constructor
  · intro h k
    have p : e ⋆ f = e := (h (some f) none).mp ((k (some f) none).mpr hf)
    have q : f ⋆ e = f := (k (some e) none).mp ((h (some e) none).mpr he)
    exact p.symm.trans ((B.comm he hf).trans q)
  · intro h k
    have p := (h f hf).mp ((k f hf).mpr hf)
    have q := (k e he).mp ((h e he).mpr he)
    exact p.symm.trans ((B.comm hf he).trans q)

theorem mu_separates {D : Data S} (H : Laws D) : Sep (C:=muCg H) := by
  intro e f he hf h
  change SameAction D e f at h
  exact (H.fix he).symm.trans (h.1.trans (H.fix hf))
namespace Example
open MatrixUnits MatrixUnits.M
theorem empty_idempotent_part : ¬ ∃ f, idem f ∧ MixedH (m:=mul) b f := by
  rintro ⟨f,hf,hl,hr⟩
  have s : mul f d = f := (hl (some d) none).mp rfl
  have p : mul a f = f := (hr a rfl).mp rfl
  cases f <;> first | contradiction | skip
  have z : mul MatrixUnits.M.z b = b := (hr MatrixUnits.M.z rfl).mpr rfl
  contradiction
end Example
end ThesisAudit.Separation
