import Std
namespace ThesisAudit.PowerRepair
variable {S : Type u} (op : S → S → S)
-- p x k denotes x^(k+1); a unit is not required.
def p (x : S) : Nat → S
  | 0 => x
  | k+1 => op (p x k) x
variable (assoc : ∀ a b c, op (op a b) c = op a (op b c))
include assoc in
private theorem joinP (x : S) (a b : Nat) :
    op (p op x a) (p op x b) = p op x (a+b+1) := by
  induction b with
  | zero => rfl
  | succ b ih => change op (p op x a) (op (p op x b) x) = op (p op x (a+b+1)) x; rw [← assoc, ih]
private theorem tailP (x : S) (k : Nat) (h : p op x (k+1) = p op x k) (d : Nat) :
    p op x (k+d) = p op x k := by
  induction d with
  | zero => rfl
  | succ d ih => change op (p op x (k+d)) x = _; rw [ih]; exact h
-- Apply on S/rho, with equality of congruence classes.
include assoc in
theorem all_of_two (two : ∀ z, op (op z z) z = op z z → op z z = z)
    (x : S) (k : Nat) : p op x (k+1) = p op x k → op x x = x := by
  induction k with
  | zero => exact fun h => h
  | succ k ih =>
    intro h
    let z := p op x k
    have hs : op z z = p op x (k+1) := by
      rw [show op z z = p op x (k+k+1) from joinP op assoc x k k]
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using tailP op x (k+1) h k
    have hc : op (op z z) z = p op x (k+1) := by
      change op (op z z) (p op x k) = _; rw [hs, joinP op assoc]; exact tailP op x (k+1) h (k+1)
    exact ih (hs.symm.trans (two z (hc.trans hs.symm)))
-- A single fixed exponent m+2, uniform in x, implies the exponent-two test.
include assoc in
theorem all_of_uniform (m : Nat)
    (hm : ∀ z, p op z (m+2) = p op z (m+1) → op z z = z)
    (x : S) (k : Nat) : p op x (k+1) = p op x k → op x x = x := by
  apply all_of_two op assoc _ x k
  intro z hz
  apply hm
  have h : p op z 2 = p op z 1 := hz
  exact (tailP op z 1 h (m+1) |>.trans (tailP op z 1 h m).symm) |> fun q => by
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using q
end ThesisAudit.PowerRepair
