import ThesisAudit.BasicAudit
namespace ThesisAudit.GreenRelations
open TraceFormula
variable {S : Type u} {m : S → S → S} (assoc : ∀ x y z, m (m x y) z = m x (m y z))
local infixl:70 " ⋆ " => m
def R (m : S → S → S) (x y : S) := (∃ s, act m x s = y) ∧ (∃ t, act m y t = x)
def L (m : S → S → S) := R (flip m)
def Regular (m : S → S → S) (x : S) := ∃ t, m (m x t) x = x
include assoc in
private theorem extend {a b c} (h : ∃ s, act m a s = b) (k : ∃ s, act m b s = c) : ∃ s, act m a s = c := by
  obtain ⟨s,rfl⟩ := h; obtain ⟨t,rfl⟩ := k
  cases s with
  | none => exact ⟨t,rfl⟩
  | some x => cases t with
    | none => exact ⟨some x,rfl⟩
    | some y => exact ⟨some (x ⋆ y),(assoc a x y).symm⟩
include assoc in
theorem R_equiv : Equivalence (R m) := ⟨fun _ => ⟨⟨none,rfl⟩,⟨none,rfl⟩⟩, fun h => h.symm, fun h k => ⟨extend assoc h.1 k.1,extend assoc k.2 h.2⟩⟩
include assoc in
theorem L_equiv : Equivalence (L m) := R_equiv (m:=flip m) (fun a b c => (assoc c b a).symm)
include assoc in
theorem regR (x : S) : Regular m x ↔ ∃ e, e ⋆ e = e ∧ R m x e := by
  constructor
  · rintro ⟨t,ht⟩; exact ⟨x ⋆ t,by rw [← assoc,ht],⟨some t,rfl⟩,⟨some x,ht⟩⟩
  · rintro ⟨e,he,⟨s,hs⟩,⟨v,hv⟩⟩
    have fix : e ⋆ x = x := by rw [← hv]; cases v with | none => exact he | some a => exact (assoc _ _ _).symm.trans (congrArg (fun z => z ⋆ a) he)
    cases s with
    | none => change x = e at hs; exact ⟨e,by rw [hs,he,he]⟩
    | some t => change x ⋆ t = e at hs; exact ⟨t,by rw [hs,fix]⟩
include assoc in
theorem regL (x : S) : Regular m x ↔ ∃ e, e ⋆ e = e ∧ L m x e := by
  refine Iff.trans ?_ (regR (m:=flip m) (fun a b c => (assoc c b a).symm) x)
  exact ⟨fun ⟨t,h⟩ => ⟨t,(assoc x t x).symm.trans h⟩,fun ⟨t,h⟩ => ⟨t,(assoc x t x).trans h⟩⟩
include assoc in
theorem L_star {a b} (h : L m a b) : Lstar m a b := by
  have one {x y} (z : ∃ s, act (flip m) x s = y) (u v) (k : act m x u = act m x v) : act m y u = act m y v := by
    obtain ⟨s,rfl⟩ := z; cases s with
    | none => exact k
    | some t =>
      have law (w : Option S) : act m (t ⋆ x) w = t ⋆ act m x w := by cases w with | none => rfl | some r => exact assoc _ _ _
      exact (law u).trans ((congrArg (m t) k).trans (law v).symm)
  exact fun u v => ⟨one h.1 u v,one h.2 u v⟩
theorem star_tilde {a b} (h : Lstar m a b) : Rtilde (flip m) a b := fun e _ => h (some e) none
include assoc in
theorem R_star {a b} (h : R m a b) : Lstar (flip m) a b := L_star (m:=flip m) (fun x y z => (assoc z y x).symm) h
include assoc in
theorem R_idem {e f} (he : e ⋆ e = e) (hf : f ⋆ f = f) : Rtilde m e f ↔ R m e f := by
  constructor
  · intro h; exact ⟨⟨some f,(h e he).mp he⟩,⟨some e,(h f hf).mpr hf⟩⟩
  · intro h x _; exact R_star assoc h (some x) none
-- The two-element null semigroup witnesses loss of reflexivity without S¹.
def nullMul (_ _ : Bool) := false
theorem missing_one : (∀ a b c : Bool, nullMul (nullMul a b) c = nullMul a (nullMul b c)) ∧ ¬ ∃ s : Bool, nullMul true s = true := by decide
end ThesisAudit.GreenRelations
