import ThesisAudit.GreenFoundation
namespace ThesisAudit.Nine
open TraceFormula KernelMeet
variable {S : Type u} {m : S → S → S}
local infixl:70 " ⋆ " => m
-- Literal (i) has the star clause twice. No plus-fixing premise.
structure Printed (m : S → S → S) (s p : S → S) : Prop where
  assoc x y z : m (m x y) z = m x (m y z)
  comm {x y} : m x x = x → m y y = y → m x y = m y x
  i x : m x x = x → x = s x
  ii x : s x = s (s x) ∧ p x = p (p x)
  iii x : m x (s x) = x ∧ m (p x) x = x
  iv x y : m (s x) (s y) = m (s y) (s x) ∧ m (p x) (p y) = m (p y) (p x)
  v x y : m (s x) y = m y (s (m x y)) ∧ m x (p y) = m (p (m x y)) x
  vi x y : s (m x y) = m (s (m x y)) (s y) ∧ p (m x y) = m (p x) (p (m x y))
  vii x y : s (m x y) = s (m (s x) y) ∧ p (m x y) = p (m x (p y))
  viii x : m (s x) (s x) = s x ∧ m (p x) (p x) = p x
  ix x : (∀ a b, act m x a = act m x b → act m (s x) a = act m (s x) b) ∧ (∀ e, m e e = e → m e x = x → m e (p x) = p x)
variable {s p : S → S} (P : Printed m s p)
include P in
theorem omitted {e} (he : e ⋆ e = e) : p e = e := ((P.ix e).2 e he he).symm.trans ((P.comm he (P.viii e).2).trans (P.iii e).2)
include P in
private theorem l (x : S) : Lstar m x (s x) := by
  intro a b; refine ⟨(P.ix x).1 a b,?_⟩
  have eq (v) : x ⋆ act m (s x) v = act m x v := by
    cases v with | none => exact (P.iii x).1 | some y => exact (P.assoc _ _ _).symm.trans (congrArg (fun z => z ⋆ y) (P.iii x).1)
  intro h; exact (eq a).symm.trans ((congrArg (m x) h).trans (eq b))
include P in
private theorem r (x : S) : Rtilde m x (p x) := by
  intro e he; refine ⟨(P.ix x).2 e he,?_⟩
  intro h; exact (congrArg (m e) (P.iii x).2.symm).trans ((P.assoc _ _ _).symm.trans ((congrArg (fun z => z ⋆ x) h).trans (P.iii x).2))
include P in
private theorem same {x y} (h : Rtilde m x y) : p x = p y := by
  have a := (P.ix x).2 _ (P.viii y).2 ((h _ (P.viii y).2).mpr (P.iii y).2)
  have b := (P.ix y).2 _ (P.viii x).2 ((h _ (P.viii x).2).mp (P.iii x).2)
  exact a.symm.trans ((P.comm (P.viii y).2 (P.viii x).2).trans b)
include P in
theorem toGreen : ∃ B : GreenBase m, TypeA B ∧ star B = s ∧ plus B = p := by
  have B : GreenBase m := {
    assoc := P.assoc, comm := P.comm
    left := fun x => ⟨_,(P.viii x).1,l P x⟩
    right := fun x => ⟨_,(P.viii x).2,r P x⟩
    cc := by
      intro x y h z e he
      have eq := (P.vii z x).2.trans ((congrArg (fun u => p (z ⋆ u)) (same P h)).trans (P.vii z y).2.symm)
      exact (r P _ e he).trans (by rw [eq]; exact (r P _ e he).symm) }
  have st : star B = s := by
    funext x; have h : Lstar m x (star B x) := (B.left x).choose_spec.2
    have i : star B x ⋆ star B x = star B x := (B.left x).choose_spec.1
    have a : star B x ⋆ s x = star B x := (h (some _) none).mp (P.iii x).1
    have b : s x ⋆ star B x = s x := (l P x (some (star B x)) none).mp ((h _ _).mpr i)
    exact a.symm.trans ((P.comm i (P.viii x).1).trans b)
  have pl : plus B = p := by
    funext x; exact (omitted P (B.right x).choose_spec.1).symm.trans (same P (B.right x).choose_spec.2).symm
  refine ⟨B,?_,st,pl⟩; constructor
  · intro x e he; rw [pl]; exact (P.v x e).2.symm.trans (congrArg (m x) (omitted P he))
  · intro x e he; rw [st]; exact (P.v e x).1.symm.trans (congrArg (fun z => z ⋆ x) (P.i e he).symm)
theorem fromGreen (B : GreenBase m) (W : TypeA B) : Printed m (star B) (plus B) := by
  let D := baseData B W (diagonal m) diagonal_is_least.1
  let H := baseLaws B W (diagonal m) diagonal_is_least.1
  have fix {e} (he : e ⋆ e = e) : plus B e = e := by
    have i : plus B e ⋆ plus B e = plus B e := D.ipl e
    have u : plus B e ⋆ e = e := D.unitL e
    have z : e ⋆ plus B e = plus B e := ((B.right e).choose_spec.2 e he).mp he
    exact z.symm.trans ((B.comm he i).trans u)
  refine ⟨B.assoc,@B.comm,fun _ h => (H.fix h).symm,fun x => ⟨(H.fix (D.ist x)).symm,(fix (D.ipl x)).symm⟩,
    fun x => ⟨D.unitR x,D.unitL x⟩,fun x y => ⟨B.comm (D.ist x) (D.ist y),B.comm (D.ipl x) (D.ipl y)⟩,?_,?_,
    fun x y => ⟨(H.prodS x y).symm,(H.prodP x y).symm⟩,fun x => ⟨D.ist x,D.ipl x⟩,?_⟩
  · intro x y; exact ⟨(D.moveL y _ (D.ist x)).symm.trans (congrArg (m y) (H.prodS x y)),(D.moveR x _ (D.ipl y)).symm.trans (congrArg (fun u => u ⋆ x) (H.prodP x y))⟩
  · intro x y
    have sx : y ⋆ star B y = y := D.unitR y
    have py : plus B x ⋆ x = x := D.unitL x
    have a : x ⋆ y ⋆ star B y = x ⋆ y := by rw [B.assoc,sx]
    have b : plus B x ⋆ (x ⋆ y) = x ⋆ y := by rw [← B.assoc,py]
    exact ⟨(((B.left (x ⋆ y)).choose_spec.2 (some (star B y)) none).mp a).symm,(((B.right (x ⋆ y)).choose_spec.2 _ (D.ipl x)).mp b).symm⟩
  · intro x; exact ⟨fun a b => ((B.left x).choose_spec.2 a b).mp,fun e he => ((B.right x).choose_spec.2 e he).mp⟩
theorem equivalent : Printed m s p ↔ ∃ B : GreenBase m, TypeA B ∧ star B = s ∧ plus B = p := by
  refine ⟨fun h => toGreen h,?_⟩
  rintro ⟨B,W,rfl,rfl⟩; exact fromGreen B W
end ThesisAudit.Nine
