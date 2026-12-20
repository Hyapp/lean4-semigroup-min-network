import ThesisAudit.CentralPowers
namespace ThesisAudit.HClassAudit
open KernelMeet TraceFormula PowerRepair
variable {S : Type u} {m : S → S → S} (B : GreenBase m) {e : S} (he : m e e = e)
local infixl:70 " ⋆ " => m
abbrev Member (a : S) := MixedH (m:=m) a e
include he in
theorem units {a : S} (h : Member (m:=m) (e:=e) a) : e ⋆ a = a ∧ a ⋆ e = a :=
  ⟨(h.2 e he).mpr he,(h.1 (some e) none).mpr he⟩
include B he in
theorem closed {a b : S} (ha : Member (m:=m) (e:=e) a) (hb : Member (m:=m) (e:=e) b) : Member (m:=m) (e:=e) (a ⋆ b) := by
  have eb := (units he hb).1; have ae := (units he ha).2
  constructor
  · intro s t; have actProd (x : S) (v : Option S) : act m (x ⋆ b) v = x ⋆ act m b v := by cases v with | none => rfl | some z => exact B.assoc x b z
    rw [actProd,actProd]; refine (ha.1 (some (act m b s)) (some (act m b t))).trans ?_
    change e ⋆ act m b s = e ⋆ act m b t ↔ _; rw [← actProd,← actProd,eb]; exact hb.1 s t
  · intro f hf; have h := B.cc hb.2 a f hf; rw [ae] at h; exact h.trans (ha.2 f hf)
include he in
theorem left_cancel {a b c : S} (ha : Member (m:=m) (e:=e) a) (hb : Member (m:=m) (e:=e) b) (hc : Member (m:=m) (e:=e) c) (eq : a ⋆ b = a ⋆ c) : b = c := by
  have h : e ⋆ b = e ⋆ c := (ha.1 (some b) (some c)).mp eq
  rwa [(units he hb).1,(units he hc).1] at h
-- The carrier is the actual mixed Green class, not a monoid structure assumed on S.
abbrev Carrier (m : S → S → S) (e : S) := {x : S // MixedH (m:=m) x e}
def one : Carrier m e := ⟨e,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
def times (B : GreenBase m) (he : m e e = e) (x y : Carrier m e) : Carrier m e := ⟨x.val ⋆ y.val,closed B he x.property y.property⟩
theorem class_monoid : (∀ x y z : Carrier m e, times B he (times B he x y) z = times B he x (times B he y z)) ∧ (∀ x, times B he one x = x ∧ times B he x one = x) ∧ (∀ x y z, times B he x y = times B he x z → y = z) := by
  refine ⟨fun x y z => Subtype.ext (B.assoc _ _ _),fun x => ⟨Subtype.ext (units he x.property).1,Subtype.ext (units he x.property).2⟩,?_⟩
  intro x y z h; exact Subtype.ext (left_cancel he x.property y.property z.property (congrArg Subtype.val h))
end ThesisAudit.HClassAudit
