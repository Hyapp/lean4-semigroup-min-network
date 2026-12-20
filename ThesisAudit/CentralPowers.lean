import ThesisAudit.GreenFoundation
namespace ThesisAudit.CentralPowers
open TraceFormula KernelMeet PowerRepair
variable {S : Type u} {m : S → S → S} (asc : ∀ x y z, m (m x y) z = m x (m y z))
local infixl:70 " ⋆ " => m
variable (st pl : S → S) (si : ∀ x, m (st x) (st x) = st x) (pi' : ∀ x, m (pl x) (pl x) = pl x)
variable (ls : ∀ x, Lstar m x (st x)) (rs : ∀ x, Rtilde m x (pl x))
variable (comm : ∀ {e f}, m e e = e → m f f = f → m e f = m f e)
def Cent (a : S) := ∀ e, m e e = e → m e a = m a e
include si pi' ls rs in
theorem supports {a} (h : Cent (m:=m) a) : st a = pl a ∧ MixedH (m:=m) a (st a) := by
  have ur : a ⋆ st a = a := ((ls a) (some _) none).mpr (si a)
  have ul := ((rs a) _ (pi' a)).mpr (pi' a)
  have h1 : st a ⋆ pl a = st a := ((ls a) (some _) none).mp ((h _ (pi' a)).symm.trans ul)
  have h2 := ((rs a) _ (si a)).mp ((h _ (si a)).trans ur)
  have eq := h1.symm.trans h2
  exact ⟨eq,ls a,eq.symm ▸ rs a⟩
include asc in
private theorem actprod (a b : S) (v : Option S) : act m (a ⋆ b) v = a ⋆ act m b v := by cases v with | none => rfl | some x => exact asc a b x
include asc si pi' ls rs comm in
theorem all_powers {a : S} (h : Cent (m:=m) a) (j : Nat) : st (p m a j) = st a ∧ pl (p m a j) = pl a := by
  have same := (supports st pl si pi' ls rs h).1
  have fix : st a ⋆ a = a := (h _ (si a)).trans (((ls a) (some _) none).mpr (si a))
  have central (n : Nat) : Cent (m:=m) (p m a n) := by
    induction n with | zero => exact h | succ n ih => intro e he; change e ⋆ (p m a n ⋆ a) = p m a n ⋆ a ⋆ e; rw [← asc,ih e he,asc,h e he,← asc]
  have rel (n : Nat) : Lstar m (p m a n) (st a) := by
    induction n with
    | zero => exact ls a
    | succ n ih => intro v w; change act m (p m a n ⋆ a) v = act m (p m a n ⋆ a) w ↔ _
                   rw [actprod asc,actprod asc]; refine (ih (some (act m a v)) (some (act m a w))).trans ?_
                   change st a ⋆ act m a v = st a ⋆ act m a w ↔ _
                   rw [← actprod asc,← actprod asc,fix]; exact ls a v w
  let b := p m a j
  have uniq (v w : Option S) := ((ls b v w).symm.trans (rel j v w))
  have h1 : st b ⋆ st a = st b := (uniq (some (st a)) none).mpr (si a)
  have h2 : st a ⋆ st b = st a := (uniq (some (st b)) none).mp (si b)
  have eq := h1.symm.trans ((comm (si b) (si a)).trans h2)
  exact ⟨eq,((supports st pl si pi' ls rs (central j)).1).symm.trans (eq.trans same)⟩
end ThesisAudit.CentralPowers
