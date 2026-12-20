import ThesisAudit.MinNetwork

/-! # The min-network theorem

The public statement uses the universal congruence as its seed. `levels` also
accepts arbitrary good P-congruences. Exponent j+1 is represented by j.
-/
namespace ThesisAudit
open KernelMeet
variable {S : Type u} {m : S → S → S} (B : GreenBase m) (W : TypeA B)

noncomputable def alpha (n : Nat) : Cg m := (levels B W universal n).1.c
noncomputable def beta (n : Nat) : Cg m := (levels B W universal n).2.c

/-- The least elements are taken among good congruences, ordered by inclusion. -/
theorem min_network (n : Nat) :
    Good (alpha B W n) ∧ AllP (alpha B W n) ∧
    Good (beta B W n) ∧ AllP (beta B W n) ∧
    Incl (alpha B W (n+1)) (beta B W n) ∧ TrEq (alpha B W (n+1)) (beta B W n) ∧
    Incl (beta B W (n+1)) (alpha B W n) ∧
    (∀ x, Kernel (beta B W (n+1)) x ↔ Kernel (alpha B W n) x) ∧
    (∀ j, Qn (beta B W n) (beta B W (n+2)) j ∧
      ∀ V : Cg m, Good V → Qn (beta B W n) V j → Incl (beta B W (n+2)) V) ∧
    (∀ j, Rn (alpha B W (n+3)) (beta B W n) j) ∧
    (∀ V : Cg m, Good V → (∀ j, Rn V (beta B W n) j) → Incl (alpha B W (n+3)) V) := by
  let v := levels B W universal n
  obtain ⟨i,t,k,h⟩ := edges B W universal n
  exact ⟨v.1.good,v.1.p,v.2.good,v.2.p,i,t,k,h,
    network_Q B W universal n,network_R B W universal n⟩
end ThesisAudit
