import ThesisAudit.KernelMeet
import ThesisAudit.PowerRepair
namespace ThesisAudit.KernelMeet
open TraceFormula
variable {S : Type u} {m : S → S → S} (C : Cg m) (A : Support m)
local infixl:70 " ⋆ " => m
-- Good congruences preserve the unique right support, without assuming lifting.
theorem star_compat (hc : Good C) {x y : S} (h : C.r x y) : C.r (A.st x) (A.st y) := by
  have E := C.iseqv
  have fix {a b : S} (hab : C.r a b) : C.r (A.st a ⋆ A.st b) (A.st a) := by
    have hh := C.comp hab (E.refl (A.st b)); rw [A.unit] at hh
    exact (((tests_iff C).mpr hc).1 (A.green a) (some (A.st b)) none).mp (E.trans hh (E.symm hab))
  have h2 := fix (E.symm h)
  rw [A.comm (A.idem y) (A.idem x)] at h2
  exact E.trans (E.symm (fix h)) h2

-- Left weak type A law: e*x = x*(e*x)*. No lifting lemma used as a premise.
variable (wa : ∀ (e x : S), m e e = e → m e x = m x (A.st (m e x)))
include wa in
theorem idempotent_lift (hc : Good C) {x : S} (h : C.r (x ⋆ x) x) : C.r x (A.st x) := by
  have E := C.iseqv
  have hf : C.r (A.st x ⋆ x) (A.st x) :=
    (((tests_iff C).mpr hc).1 (A.green x) (some x) none).mp h
  have hs := star_compat C A hc hf
  have hid : A.st (A.st x) = A.st x := by
    have z : A.st (A.st x) ⋆ A.st x = A.st (A.st x) :=
      ((A.green (A.st x)) (some (A.st x)) none).mp (A.idem x)
    rw [A.comm (A.idem (A.st x)) (A.idem x),A.unit] at z
    exact z.symm
  rw [hid] at hs
  have hh := C.comp (E.refl x) hs
  rw [← wa (A.st x) x (A.idem x), A.unit] at hh
  exact E.trans (E.symm hh) hf

theorem square_of_kernel {x : S} (h : Kernel C x) : C.r (x ⋆ x) x := by
  obtain ⟨e,he,hxe⟩ := h
  have hh := C.comp hxe hxe; rw [he] at hh
  exact C.iseqv.trans hh (C.iseqv.symm hxe)

-- n encodes the positive exponent n+1; goodness is a separate premise.
def AllP := ∀ x n, C.r (PowerRepair.p m x (n+1)) (PowerRepair.p m x n) → C.r (x ⋆ x) x
include wa in
theorem k_preserves (hc : Good C) (hp : AllP C) : Good (k C) ∧ AllP (k C) := by
  obtain ⟨hk,hker,hmin⟩ := minimum C A hc
  have sub := @hmin C hc (fun _ => Iff.rfl)
  refine ⟨hk,?_⟩
  intro x n h
  have hsq := hp x n (sub h)
  have hx : Kernel C x := ⟨A.st x,A.idem x,idempotent_lift C A wa hc hsq⟩
  exact square_of_kernel _ ((hker x).mpr hx)
end ThesisAudit.KernelMeet
