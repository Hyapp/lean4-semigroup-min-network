import ThesisAudit.RInterval
namespace ThesisAudit.KernelMeet
open PowerRepair
variable {S : Type u} {m : S → S → S} (B : GreenBase m) (W : TypeA B)
structure Node (m : S → S → S) where
  c : Cg m
  good : Good c
  p : AllP c
noncomputable def nt (a : Node m) : Node m := by
  let T := traceStep B W a.c a.good
  have ht := (traceStep_spec B W a.c a.good).1
  refine ⟨T,ht,?_⟩
  intro y j h
  have hx := T.comp (T.iseqv.refl y) h
  have z := (step_transfer B W a.c a.good a.p j).1 y y hx (a.c.iseqv.refl y)
  exact (kernelStep_spec B T ht).2.2 T ht (fun _ => Iff.rfl) z
noncomputable def nk (a : Node m) : Node m := ⟨k a.c,(kernelStep_spec B a.c a.good).1,kernelStep_P B W a.c a.good a.p⟩
noncomputable def levels (start : Node m) : Nat → Node m × Node m
  | 0 => (start,start)
  | n+1 => let prev := levels start n; (nt B W prev.2,nk B W prev.1)
def universal : Node m := by
  let c : Cg m := {r := fun _ _ => True, iseqv := ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩,comp := fun _ _ => trivial}
  exact ⟨c,(tests_iff _).mp ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩,fun _ _ _ => trivial⟩
theorem edges (a : Node m) (n : Nat) : let v := levels B W a n; let w := levels B W a (n+1); Incl w.1.c v.2.c ∧ TrEq w.1.c v.2.c ∧ Incl w.2.c v.1.c ∧ ∀ x, Kernel w.2.c x ↔ Kernel v.1.c x := by
  let v := levels B W a n
  have t := traceStep_spec B W v.2.c v.2.good
  have k' := kernelStep_spec B v.1.c v.1.good
  exact ⟨t.2.2 _ (fun {_ _} _ _ => Iff.rfl),t.2.1,k'.2.2 _ v.1.good (fun _ => Iff.rfl),k'.2.1⟩
theorem network_Q (a : Node m) (n j : Nat) : let v := (levels B W a n).2; let w := (levels B W a (n+2)).2; Qn v.c w.c j ∧ ∀ V : Cg m, Good V → Qn v.c V j → Incl w.c V := by
  let v := (levels B W a n).2
  have z := step_transfer B W v.c v.good v.p j
  have k' := (edges B W a (n+1)).2.2.1
  exact ⟨fun x y h xy => z.1 x y (k' h) xy,z.2⟩
theorem network_R (a : Node m) (n : Nat) : let v := (levels B W a n).2; let w := (levels B W a (n+3)).1; (∀ j, Rn w.c v.c j) ∧ ∀ V : Cg m, Good V → (∀ j, Rn V v.c j) → Incl w.c V := by
  let v := (levels B W a n).2
  let u := (levels B W a (n+2)).2
  let w := (levels B W a (n+3)).1
  have h := original_min_R B W v.c v.good v.p
  have t := traceStep_spec B W u.c u.good
  have lo : Incl (rMeet v.c) w.c := h.2.2.2.1 _ t.2.1
  have hi : Incl w.c (rMeet v.c) := t.2.2 _ h.2.2.1
  exact ⟨fun j x y hx xy e he => lo (h.2.1 j x y (hi hx) xy e he),fun V hv hr {_ _} z => h.2.2.2.2 V hv hr (hi z)⟩
end ThesisAudit.KernelMeet
