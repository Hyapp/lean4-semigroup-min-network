import ThesisAudit.PullbackR
namespace ThesisAudit.KernelMeet
open TraceFormula
variable {S : Type u} {D : Data S} (H : Laws D)
local infixl:70 " ⋆ " => D.m
-- beta need not be good. Only C (the larger congruence) is used for lifting.
include H in
theorem R_of_trace_below (ls : ∀ a, Lstar D.m a (D.st a)) (G C B : Cg D.m)
    (hc : Good C) (below : Incl B C) (trace : TrEq B C) (j : Nat) (hq : Qn G C j) : Rn B G j := by
  let A : Support D.m := ⟨D.st,D.ist,D.unitR,ls,@H.comm⟩
  intro x y h xy e he
  have hy := idempotent_lift C A (fun f z hf => (D.moveL z f hf).symm) hc (hq x y (below h) xy)
  change C.r y (D.st y) at hy
  have h1 := C.comp (C.iseqv.refl e) hy
  have h2 := C.comp hy (C.iseqv.refl e)
  rw [H.comm he (D.ist y)] at h1
  have hs := star_compat C A hc (C.iseqv.trans h1 (C.iseqv.symm h2))
  have hb := (trace (D.ist _) (D.ist _)).mpr hs
  have hh := B.comp (B.iseqv.refl y) hb
  change B.r (y ⋆ D.st (e ⋆ y)) (y ⋆ D.st (y ⋆ e)) at hh
  rwa [D.moveL y e he,H.restrictS y he,← H.assoc,D.unitR] at hh

-- Reuse the same algebra and change only the trace relation for the second t step.
def traceData (C : Cg D.m) (sc : ∀ {a b}, C.r a b → C.r (D.st a) (D.st b))
    (pc : ∀ {a b}, C.r a b → C.r (D.pl a) (D.pl b)) : Data S :=
  { D with
    pi := C.r
    symm := C.iseqv.symm
    trans := C.iseqv.trans
    normalR := fun a {_ _} _ _ h => pc (C.comp (C.iseqv.refl a) h)
    normalL := fun a {_ _} _ _ h => sc (C.comp h (C.iseqv.refl a)) }
def traceLaws (H : Laws D) (C : Cg D.m) (sc : ∀ {a b}, C.r a b → C.r (D.st a) (D.st b))
    (pc : ∀ {a b}, C.r a b → C.r (D.pl a) (D.pl b)) : Laws (traceData C sc pc) :=
  { H with refl := fun _ => C.iseqv.refl _, meet := fun {_ _ _ _} h k => C.comp h k }

theorem gamma3_verified (G : Cg D.m) (hg : Good G) (pg : AllP G)
    (ls : ∀ a, Lstar D.m a (D.st a)) (rs : ∀ a, Rtilde D.m a (D.pl a))
    (rp : ∀ e x, e ⋆ e = e → D.pl (e ⋆ x) = e ⋆ D.pl x)
    (tr : ∀ {e f}, e ⋆ e = e → f ⋆ f = f → (D.pi e f ↔ G.r e f)) :
    let C := k (traceCg H)
    ∃ B : Cg D.m, Good B ∧ TrEq B C ∧ (∀ V : Cg D.m, TrEq V C → Incl B V) ∧ ∀ j, Rn B G j := by
  let C := k (traceCg H)
  have qc := integrated_Qn H G hg pg ls rs rp tr
  have hc : Good C := (qc 0).1
  let A : Support D.m := ⟨D.st,D.ist,D.unitR,ls,@H.comm⟩
  have pc {a b} (h : C.r a b) : C.r (D.pl a) (D.pl b) := by
    have fix {x y} (hxy : C.r x y) : C.r (D.pl y ⋆ D.pl x) (D.pl x) := by
      have hh := C.comp (C.iseqv.refl (D.pl y)) hxy; rw [D.unitL] at hh
      exact (((tests_iff C).mpr hc).2 (rs x) (D.pl y) (by rw [D.ipl]; exact C.iseqv.refl _)).mp (C.iseqv.trans hh (C.iseqv.symm hxy))
    have h2 := fix (C.iseqv.symm h); rw [H.comm (D.ipl a) (D.ipl b)] at h2
    exact C.iseqv.trans (C.iseqv.symm (fix h)) h2
  have sc {a b} (h : C.r a b) : C.r (D.st a) (D.st b) := star_compat C A hc h
  let D' := traceData C sc pc
  let H' : Laws D' := traceLaws H C sc pc
  let B := traceCg H'
  have trace : TrEq B C := fun {_ _} he hf => sigma_trace H' he hf
  have lower (V : Cg D.m) (v : TrEq V C) : Incl B V := fun {_ _} h => lower_bound D' V.r V.iseqv V.comp (fun he hf z => (v he hf).mpr z) h
  refine ⟨B,⟨fun h => sigma_good_L H' h,fun h => sigma_good_R H' rp h⟩,trace,lower,?_⟩
  exact fun j => R_of_trace_below H ls G C B hc (lower C (fun {_ _} _ _ => Iff.rfl)) trace j (qc j).2.1

-- Construct, rather than postulate, the least good all-exponents R-congruence.
variable {m : S → S → S}
def rMeet (G : Cg m) := meet (fun i : {B : Cg m // Good B ∧ ∀ j, Rn B G j} => i.val)
theorem rMeet_spec (G : Cg m) : Good (rMeet G) ∧ (∀ j, Rn (rMeet G) G j) ∧
    ∀ B : Cg m, Good B → (∀ j, Rn B G j) → Incl (rMeet G) B := by
  refine ⟨meet_good _ (fun i => i.property.1),?_,?_⟩
  · intro j x y h xy e he i; exact i.property.2 j x y (h i) xy e he
  · intro B hb hr a b h; exact h ⟨B,hb,hr⟩
end ThesisAudit.KernelMeet
