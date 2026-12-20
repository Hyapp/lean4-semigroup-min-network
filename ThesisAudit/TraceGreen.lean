import ThesisAudit.TraceCongruence
namespace ThesisAudit.TraceFormula
variable {S : Type u} {D : Data S}
-- none acts as the identity even when S has no identity of its own.
def act (m : S → S → S) (x : S) : Option S → S
  | none => x | some s => m x s
def Lstar (m : S → S → S) (a b : S) := ∀ s t, act m a s = act m a t ↔ act m b s = act m b t
def Rtilde (m : S → S → S) (a b : S) := ∀ e, m e e = e → (m e a = a ↔ m e b = b)
variable (H : Laws D)
local infixl:70 " ⋆ " => D.m
include H
private theorem support_eq {a b} (h : Lstar D.m a b) : D.st a = D.st b := by
  have hb : b ⋆ D.st a = b := (h (some (D.st a)) none).mp (D.unitR a)
  have ha : a ⋆ D.st b = a := (h (some (D.st b)) none).mpr (D.unitR b)
  calc
    D.st a = D.st a ⋆ D.st b := (congrArg D.st ha).symm.trans (H.restrictS a (D.ist b))
    _ = D.st b ⋆ D.st a := H.comm (D.ist a) (D.ist b)
    _ = D.st b := (H.restrictS b (D.ist a)).symm.trans (congrArg D.st hb)
private theorem transfer {a b} (h : Lstar D.m a b) (s t : Option S)
    (hr : Right D (act D.m a s) (act D.m a t)) : Right D (act D.m b s) (act D.m b t) := by
  have hs := support_eq H h
  have same (v : Option S) : D.st (act D.m a v) = D.st (act D.m b v) := by
    cases v with
    | none => exact hs
    | some v => exact (H.prodS a v).symm.trans ((congrArg (fun z => D.st (z ⋆ v)) hs).trans (H.prodS b v))
  obtain ⟨hp,e,he,hπ,hw⟩ := hr
  rw [same s,same t] at hp; rw [same s] at hπ
  refine ⟨hp,e,he,hπ,?_⟩
  let ext (v : Option S) := v.elim e (fun w => w ⋆ e)
  have extEq (x : S) (v : Option S) : act D.m x v ⋆ e = x ⋆ ext v := by
    cases v with | none => rfl | some w => exact H.assoc x w e
  rw [extEq,extEq] at hw ⊢
  exact (h (some (ext s)) (some (ext t))).mp hw

def sigmaSetoid : Setoid S := ⟨Right D,sigma_eqv H⟩
abbrev Q := Quotient (sigmaSetoid H)
def q (x : S) : Q H := Quotient.mk _ x
def qm : Q H → Q H → Q H := Quotient.lift₂ (fun a b => q H (a ⋆ b)) (by
  intro a b c d hac hbd
  exact Quotient.sound ((sigma_eqv H).trans (sigma_right H hac b) (sigma_left H hbd c)))
private theorem reps (v : Option (Q H)) : ∃ s : Option S, ∀ x, act (qm H) (q H x) v = q H (act D.m x s) := by
  cases v with
  | none => exact ⟨none,fun _ => rfl⟩
  | some v => induction v using Quotient.inductionOn with | _ s => exact ⟨some s,fun _ => rfl⟩
theorem sigma_good_L {a b} (h : Lstar D.m a b) : Lstar (qm H) (q H a) (q H b) := by
  intro v w
  obtain ⟨s,hs⟩ := reps H v; obtain ⟨t,ht⟩ := reps H w
  rw [hs,ht,hs,ht]
  exact ⟨fun e => Quotient.sound (transfer H h s t (Quotient.exact e)),
    fun e => Quotient.sound (transfer H (fun v w => (h v w).symm) s t (Quotient.exact e))⟩
theorem sigma_good_R (restrictP : ∀ e x, e ⋆ e = e → D.pl (e ⋆ x) = e ⋆ D.pl x)
    {a b} (h : Rtilde D.m a b) : Rtilde (qm H) (q H a) (q H b) := by
  have hb := (h (D.pl a) (D.ipl a)).mp (D.unitL a)
  have ha := (h (D.pl b) (D.ipl b)).mpr (D.unitL b)
  have same : D.pl a = D.pl b := calc
    _ = D.pl b ⋆ D.pl a := (congrArg D.pl ha).symm.trans (restrictP _ _ (D.ipl b))
    _ = D.pl a ⋆ D.pl b := H.comm (D.ipl b) (D.ipl a)
    _ = _ := (restrictP _ _ (D.ipl a)).symm.trans (congrArg D.pl hb)
  intro v; induction v using Quotient.inductionOn with | _ e =>
    intro hi
    have hh := quotient_left_fixers H restrictP same (q := e) (Quotient.exact hi)
    exact ⟨fun k => Quotient.sound (hh.mp (Quotient.exact k)), fun k => Quotient.sound (hh.mpr (Quotient.exact k))⟩
end ThesisAudit.TraceFormula
