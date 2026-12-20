import ThesisAudit.MuOrder
namespace ThesisAudit.KernelMeet
open TraceFormula
variable {S : Type u} {D : Data S} (H : Laws D)
local infixl:70 " ⋆ " => D.m
private theorem chainMu {a b c : S} (h : SameAction D a b) (k : SameAction D b c) : SameAction D a c :=
  ⟨h.1.trans k.1,h.2.1.trans k.2.1,fun e he => ⟨(h.2.2 e he).1.trans (k.2.2 e he).1,(h.2.2 e he).2.trans (k.2.2 e he).2⟩⟩
-- The support identities extend the idempotent tests to arbitrary contexts.
include H in
private theorem contexts {a b : S} (h : SameAction D a b) (u : S) :
    D.st (u ⋆ a) = D.st (u ⋆ b) ∧ D.pl (a ⋆ u) = D.pl (b ⋆ u) := by
  constructor
  · rw [← H.prodS u a,← H.prodS u b]; exact (h.2.2 _ (D.ist u)).1
  · rw [← H.prodP a u,← H.prodP b u]; exact (h.2.2 _ (D.ipl u)).2
include H in
theorem mu_left {a b} (h : SameAction D a b) (c : S) : SameAction D (c ⋆ a) (c ⋆ b) := by
  refine ⟨(contexts H h c).1,?_,?_⟩
  · rw [← H.prodP c a,← H.prodP c b,h.2.1]
  · intro e he; constructor
    · rw [← H.assoc,← H.assoc]; exact (contexts H h _).1
    · rw [H.assoc,H.assoc,← H.prodP c (a ⋆ e),← H.prodP c (b ⋆ e),(h.2.2 e he).2]
include H in
theorem mu_right {a b} (h : SameAction D a b) (c : S) : SameAction D (a ⋆ c) (b ⋆ c) := by
  refine ⟨?_,(contexts H h c).2,?_⟩
  · rw [← H.prodS a c,← H.prodS b c,h.1]
  · intro e he; constructor
    · rw [← H.assoc,← H.assoc,← H.prodS (e ⋆ a) c,← H.prodS (e ⋆ b) c,(h.2.2 e he).1]
    · rw [H.assoc,H.assoc]; exact (contexts H h _).2

def muCg : Cg D.m where
  r := SameAction D
  iseqv := ⟨fun _ => ⟨rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩, fun h => ⟨h.1.symm,h.2.1.symm,fun e he => ⟨(h.2.2 e he).1.symm,(h.2.2 e he).2.symm⟩⟩,chainMu⟩
  comp := fun h k => chainMu (mu_right H h _) (mu_left H k _)

theorem mu_greatest (ls : ∀ a, Lstar D.m a (D.st a)) (rs : ∀ a, Rtilde D.m a (D.pl a))
    (rp : ∀ e x, e ⋆ e = e → D.pl (e ⋆ x) = e ⋆ D.pl x) :
    (∀ {a b}, (muCg H).r a b → MixedH (m:=D.m) a b) ∧
    ∀ C : Cg D.m, (∀ {a b}, C.r a b → MixedH (m:=D.m) a b) → ∀ {a b}, C.r a b → (muCg H).r a b := by
  constructor
  · intro a b h; change SameAction D a b at h; constructor
    · intro s t; exact (ls a s t).trans (h.1 ▸ (ls b s t).symm)
    · intro e he; exact (rs a e he).trans (h.2.1 ▸ (rs b e he).symm)
  · intro C sub a b h; exact le_mu_tests H rp C sub h
end ThesisAudit.KernelMeet
