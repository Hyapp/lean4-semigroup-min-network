import ThesisAudit.TraceGreen
namespace ThesisAudit.KernelMeet
open TraceFormula
variable {S : Type u} {m : S → S → S}
structure Cg (m : S → S → S) extends Setoid S where
  comp : ∀ {a b c d}, r a b → r c d → r (m a c) (m b d)
variable (C : Cg m)
abbrev Q := Quotient C.toSetoid
def q (a : S) : Q C := Quotient.mk _ a
def prod : Q C → Q C → Q C := Quotient.lift₂ (fun a b => q C (m a b)) (by
  intro _ _ _ _ h k; exact Quotient.sound (C.comp h k))
def Good := (∀ {a b}, Lstar m a b → Lstar (prod C) (q C a) (q C b)) ∧
  (∀ {a b}, Rtilde m a b → Rtilde (prod C) (q C a) (q C b))
def Kernel (a : S) := ∃ e, m e e = e ∧ C.r a e
private theorem repr (v : Option (Q C)) : ∃ s : Option S, v = s.map (q C) := by
  cases v with
  | none => exact ⟨none,rfl⟩
  | some v => induction v using Quotient.inductionOn with | _ x => exact ⟨some x,rfl⟩
private theorem actq (v : Option S) (x : S) : act (prod C) (q C x) (v.map (q C)) = q C (act m x v) := by cases v <;> rfl
-- Representative-level criterion, proved equivalent to the original quotient definition.
def Tests := (∀ {a b}, Lstar m a b → ∀ s t, C.r (act m a s) (act m a t) ↔ C.r (act m b s) (act m b t)) ∧
  (∀ {a b}, Rtilde m a b → ∀ e, C.r (m e e) e → (C.r (m e a) a ↔ C.r (m e b) b))
theorem tests_iff : Tests C ↔ Good C := by
  constructor
  · rintro ⟨l,r⟩; constructor
    · intro a b h v w; obtain ⟨s,rfl⟩ := repr C v; obtain ⟨t,rfl⟩ := repr C w
      simp only [actq]; exact ⟨fun k => Quotient.sound ((l h s t).mp (Quotient.exact k)),fun k => Quotient.sound ((l h s t).mpr (Quotient.exact k))⟩
    · intro a b h v; induction v using Quotient.inductionOn with | _ e =>
        intro hi; have hr := r h e (Quotient.exact hi)
        exact ⟨fun k => Quotient.sound (hr.mp (Quotient.exact k)),fun k => Quotient.sound (hr.mpr (Quotient.exact k))⟩
  · rintro ⟨l,r⟩; constructor
    · intro a b h s t; have hl := l h (s.map (q C)) (t.map (q C)); simp only [actq] at hl
      exact ⟨fun k => Quotient.exact (hl.mp (Quotient.sound k)),fun k => Quotient.exact (hl.mpr (Quotient.sound k))⟩
    · intro a b h e hi; have hr := r h (q C e) (Quotient.sound hi)
      exact ⟨fun k => Quotient.exact (hr.mp (Quotient.sound k)),fun k => Quotient.exact (hr.mpr (Quotient.sound k))⟩
variable {I : Type v} (F : I → Cg m)
def meet : Cg m where
  r a b := ∀ i, (F i).r a b
  iseqv := ⟨fun a i => (F i).iseqv.refl a,fun h i => (F i).iseqv.symm (h i),fun h k i => (F i).iseqv.trans (h i) (k i)⟩
  comp h k i := (F i).comp (h i) (k i)
theorem meet_good (hg : ∀ i, Good (F i)) : Good (meet F) := by
  apply (tests_iff _).mp; constructor
  · intro a b h s t; exact ⟨fun k i => (((tests_iff _).mpr (hg i)).1 h s t).mp (k i),fun k i => (((tests_iff _).mpr (hg i)).1 h s t).mpr (k i)⟩
  · intro a b h e hi; exact ⟨fun k i => (((tests_iff _).mpr (hg i)).2 h e (hi i)).mp (k i),fun k i => (((tests_iff _).mpr (hg i)).2 h e (hi i)).mpr (k i)⟩
structure Support (m : S → S → S) where
  st : S → S
  idem a : m (st a) (st a) = st a
  unit a : m a (st a) = a
  green a : Lstar m a (st a)
  comm {e f} : m e e = e → m f f = f → m e f = m f e
variable (A : Support m)
theorem canonical (hc : Good C) (a : S) : Kernel C a ↔ C.r a (A.st a) := by
  constructor
  · rintro ⟨e,he,h⟩
    have E := C.iseqv
    have hae := C.comp h (E.refl e); rw [he] at hae
    have hfix : C.r (m a e) a := E.trans hae (E.symm h)
    have hs := (((tests_iff _).mpr hc).1 (A.green a) (some e) none).mp hfix
    change C.r (m (A.st a) e) (A.st a) at hs
    rw [A.comm (A.idem a) he] at hs
    have ha := C.comp h (E.refl (A.st a)); rw [A.unit] at ha
    exact E.trans ha hs
  · intro h; exact ⟨_,A.idem a,h⟩
def Candidates := {B : Cg m // Good B ∧ ∀ x, Kernel B x ↔ Kernel C x}
def k : Cg m := meet (fun i : Candidates C => i.val)
include A in
theorem minimum (hc : Good C) : Good (k C) ∧ (∀ x, Kernel (k C) x ↔ Kernel C x) ∧
    ∀ B : Cg m, Good B → (∀ x, Kernel B x ↔ Kernel C x) → ∀ {a b}, (k C).r a b → B.r a b := by
  refine ⟨meet_good _ (fun i => i.property.1), ?_, ?_⟩
  · intro x; constructor
    · rintro ⟨e,he,h⟩; exact ⟨e,he,h ⟨C,hc,fun _ => Iff.rfl⟩⟩
    · intro h; refine ⟨A.st x,A.idem x,?_⟩; intro i
      exact (canonical i.val A i.property.1 x).mp ((i.property.2 x).mpr h)
  · intro B hb hk a b h; exact h ⟨B,hb,hk⟩
end ThesisAudit.KernelMeet
