import ThesisAudit.PEquivalence
namespace ThesisAudit.KernelMeet
open TraceFormula
variable {S : Type u} {m : S → S → S} (B : GreenBase m) (W : TypeA B) (C : Cg m)
local infixl:70 " ⋆ " => m
def PrintedTests := (∀ a s t, C.r (act m a s) (act m a t) ↔ C.r (act m (star B a) s) (act m (star B a) t)) ∧
    (∀ a e, e ⋆ e = e → (C.r (e ⋆ a) a ↔ C.r (e ⋆ plus B a) (plus B a)))
-- Only the first test and the sandwich argument are needed for lifting.
include W in
theorem lift_from_tests (l : (∀ a s t, C.r (act m a s) (act m a t) ↔ C.r (act m (star B a) s) (act m (star B a) t)))
    {x} (h : C.r (x ⋆ x) x) : C.r x (star B x) := by
  have hi : star B x ⋆ star B x = star B x := (B.left x).choose_spec.1
  have ur : x ⋆ star B x = x := ((B.left x).choose_spec.2 (some _) none).mpr hi
  have comm := sandwich_comm B W C h hi
  rw [ur] at comm
  exact C.iseqv.trans (C.iseqv.symm comm) ((l x (some x) none).mp h)
include W in
theorem printed_iff : PrintedTests B C ↔ Good C := by
  rw [← tests_iff]
  constructor
  · rintro ⟨l,r⟩
    have supportL {a b} (h : Lstar m a b) : star B a = star B b := by
      have fix {x y} (z : Lstar m x y) : star B y ⋆ star B x = star B y := by
        have hx : x ⋆ star B x = x := ((B.left x).choose_spec.2 (some _) none).mpr (B.left x).choose_spec.1
        exact ((B.left y).choose_spec.2 (some (star B x)) none).mp ((z (some _) none).mp hx)
      exact (fix (fun s t => (h s t).symm)).symm.trans ((B.comm (B.left a).choose_spec.1 (B.left b).choose_spec.1).trans (fix h))
    have supportR {a b} (h : Rtilde m a b) : plus B a = plus B b := by
      have fix {x y} (z : Rtilde m x y) : plus B x ⋆ plus B y = plus B y := by
        have i := (B.right x).choose_spec.1
        exact ((B.right y).choose_spec.2 _ i).mp ((z _ i).mp (((B.right x).choose_spec.2 _ i).mpr i))
      exact (fix (fun e he => (h e he).symm)).symm.trans ((B.comm (B.right b).choose_spec.1 (B.right a).choose_spec.1).trans (fix h))
    constructor
    · intro a b h s t; exact (l a s t).trans (by rw [supportL h]; exact (l b s t).symm)
    · intro a b h x hx
      have hs := lift_from_tests B W C l hx
      have swap (v : S) : C.r (x ⋆ v) v ↔ C.r (star B x ⋆ v) v := by
        have eq := C.comp hs (C.iseqv.refl v)
        exact ⟨fun k => C.iseqv.trans (C.iseqv.symm eq) k,C.iseqv.trans eq⟩
      have i : star B x ⋆ star B x = star B x := (B.left x).choose_spec.1
      rw [swap a,swap b,r a _ i,r b _ i,supportR h]
  · rintro ⟨l,r⟩
    exact ⟨fun a => l (B.left a).choose_spec.2,fun a e he => r (B.right a).choose_spec.2 e (by rw [he]; exact C.iseqv.refl _)⟩
end ThesisAudit.KernelMeet
