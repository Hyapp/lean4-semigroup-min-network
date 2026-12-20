import ThesisAudit.KernelMeet
namespace ThesisAudit.BasicAudit
open KernelMeet
variable {S : Type u} {T : Type v} {m : S → S → S} {n : T → T → T}
def UnitOf (m : S → S → S) (e : S) := ∀ x, m e x = x ∧ m x e = x
theorem unique_unit {e f} (he : UnitOf m e) (hf : UnitOf m f) : e = f := (hf e).2.symm.trans (he f).1

def Hom (m : S → S → S) (n : T → T → T) (f : S → T) := ∀ a b, f (m a b) = n (f a) (f b)
theorem split_compat {r : S → S → Prop} (e : Equivalence r) :
    (∀ a b c d, r a b → r c d → r (m a c) (m b d)) ↔
    ((∀ x a b, r a b → r (m x a) (m x b)) ∧ (∀ x a b, r a b → r (m a x) (m b x))) := by
  constructor
  · intro h; exact ⟨fun x a b k => h x x a b (e.refl x) k,fun x a b k => h a b x x k (e.refl x)⟩
  · rintro ⟨l,r'⟩ a b c d h k; exact e.trans (r' c a b h) (l b c d k)
variable (C : Cg m)
theorem quotient_semigroup (ne : Nonempty S) (assoc : ∀ a b c, m (m a b) c = m a (m b c)) :
    Nonempty (Q C) ∧ (∀ x y z, prod C (prod C x y) z = prod C x (prod C y z)) ∧ Hom m (prod C) (q C) := by
  obtain ⟨a⟩ := ne; refine ⟨⟨q C a⟩,?_,fun _ _ => rfl⟩
  intro x y z; induction x using Quotient.inductionOn with | _ x =>
    induction y using Quotient.inductionOn with | _ y =>
      induction z using Quotient.inductionOn with | _ z => exact congrArg (q C) (assoc x y z)
-- Equality of homomorphic images, not the idempotent kernel of a congruence.
def homKernel (f : S → T) (h : Hom m n f) : Cg m where
  r x y := f x = f y
  iseqv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  comp := by intro a b c d p q; rw [h,h,p,q]
theorem factor (f : S → T) (hf : Hom m n f) (sub : ∀ a b, C.r a b → (homKernel f hf).r a b) :
    ∃ g : Q C → T, Hom (prod C) n g ∧ (∀ a, g (q C a) = f a) ∧
      (∀ t, (∃ x, g x = t) ↔ (∃ a, f a = t)) ∧
      ∀ g' : Q C → T, (∀ a, g' (q C a) = f a) → g' = g := by
  let g : Q C → T := Quotient.lift f sub
  refine ⟨g,?_,fun _ => rfl,?_,?_⟩
  · intro x y; induction x using Quotient.inductionOn with | _ x =>
      induction y using Quotient.inductionOn with | _ y => exact hf x y
  · intro t; constructor
    · rintro ⟨x,h⟩; induction x using Quotient.inductionOn with | _ a => exact ⟨a,h⟩
    · rintro ⟨a,h⟩; exact ⟨q C a,h⟩
  · intro g' h; funext x; induction x using Quotient.inductionOn with | _ a => exact h a
end ThesisAudit.BasicAudit
