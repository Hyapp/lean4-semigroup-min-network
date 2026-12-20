import ThesisAudit.IndexShift
import ThesisAudit.PEquivalence
namespace ThesisAudit.KernelMeet
open TraceFormula
variable {S : Type u} {m : S → S → S} (B : GreenBase m) (W : TypeA B) (G : Cg m) (hg : Good G) (pg : AllP G) (C : Cg m)
local infixl:70 " ⋆ " => m
include pg in
theorem upper_Q (hc : Good C) (lo : Incl (traceStep B W G hg) C) (hi : Incl C G) : ∀ j, Qn G C j := by
  apply Q_fixed_to_all G C B.assoc hi pg (j:=0)
  intro x y h xy
  let D := baseData B W G hg
  let A : Support m := ⟨D.st,D.ist,D.unitR,fun t => (B.left t).choose_spec.2,@B.comm⟩
  have hy := self_Qn B G pg 0 x y (hi h) xy
  have ys := idempotent_lift G A (fun e z he => (W.moveL z e he).symm) hg hy
  have yp : G.r y (D.pl y) := by
    have py := G.comp (G.iseqv.refl (D.pl y)) ys
    have unit : D.pl y ⋆ y = y := D.unitL y
    rw [unit,B.comm (D.ipl y) (A.idem y)] at py
    have fixed := (((tests_iff G).mpr hg).2 (B.right y).choose_spec.2 (A.st y) (by rw [A.idem]; exact G.iseqv.refl _)).mp
    have z := G.comp ys (G.iseqv.refl y)
    exact G.iseqv.trans py (fixed (G.iseqv.trans (G.iseqv.symm z) hy))
  have sp := G.iseqv.trans (star_compat G A hg xy) (G.iseqv.trans (G.iseqv.symm ys) yp)
  have cx := lo (((traceStep_spec B W G hg).2.1 (A.idem x) (D.ipl y)).mpr sp)
  have cut : C.r (A.st x ⋆ (y ⋆ y)) (A.st x ⋆ y) := (((tests_iff C).mpr hc).1 (A.green x) (some (y ⋆ y)) (some y)).mp h
  have u : D.pl y ⋆ y = y := D.unitL y
  have l := C.comp cx (C.iseqv.refl (y ⋆ y)); have r := C.comp cx (C.iseqv.refl y)
  rw [← B.assoc (D.pl y),u] at l; rw [u] at r
  exact C.iseqv.trans (C.iseqv.symm l) (C.iseqv.trans cut r)
include pg in
theorem lower_Q (lo : Incl (k (traceStep B W G hg)) C) (hi : Incl C (traceStep B W G hg)) : ∀ j, Qn G C j :=
  fun j x y h xy => lo ((step_transfer B W G hg pg j).1 x y (hi h) xy)
include pg in
theorem lower_Q_iff (hc : Good C) (hi : Incl C (traceStep B W G hg)) :
    ((∀ j, Qn G C j) ↔ ∃ j, Qn G C j) ∧ ((∃ j, Qn G C j) ↔ Incl (k (traceStep B W G hg)) C) := by
  have imp : (∃ j, Qn G C j) → Incl (k (traceStep B W G hg)) C := fun ⟨j,h⟩ => (step_transfer B W G hg pg j).2 C hc h
  exact ⟨⟨fun h => ⟨0,h 0⟩, fun h => lower_Q B W G hg pg C (imp h) hi⟩,⟨imp,fun h => ⟨0,lower_Q B W G hg pg C h hi 0⟩⟩⟩
include pg in
theorem upper_R (hc : Good C) (lo : Incl (traceStep B W G hg) C) (hi : Incl C G) : ∀ j, Rn C G j :=
  fun j => arbitrary_Qn_implies_Rn B W C G (upper_Q B W G hg pg C hc lo hi j)
include pg in
theorem comparable_Q (hc : Good C) (lo : Incl (k (traceStep B W G hg)) C) (hi : Incl C G)
    (cmp : Incl C (traceStep B W G hg) ∨ Incl (traceStep B W G hg) C) : ∀ j, Qn G C j := by
  rcases cmp with h | h
  · exact lower_Q B W G hg pg C lo h
  · exact upper_Q B W G hg pg C hc h hi
end ThesisAudit.KernelMeet
