import ThesisAudit.FinalR
namespace ThesisAudit.KernelMeet
open TraceFormula
variable {S : Type u} {m : S → S → S}
-- Chapter 2: mixed abundance, commuting idempotents, and the congruence condition.
structure GreenBase (m : S → S → S) : Prop where
  assoc a b c : m (m a b) c = m a (m b c)
  comm {e f} : m e e = e → m f f = f → m e f = m f e
  left a : ∃ e, m e e = e ∧ Lstar m a e
  right a : ∃ e, m e e = e ∧ Rtilde m a e
  cc {a b} : Rtilde m a b → ∀ c, Rtilde m (m c a) (m c b)
variable (B : GreenBase m)
noncomputable def star (a : S) := (B.left a).choose
noncomputable def plus (a : S) := (B.right a).choose
private theorem si (a : S) : m (star B a) (star B a) = star B a := (B.left a).choose_spec.1
private theorem pi' (a : S) : m (plus B a) (plus B a) = plus B a := (B.right a).choose_spec.1
private theorem ls (a : S) : Lstar m a (star B a) := (B.left a).choose_spec.2
private theorem rs (a : S) : Rtilde m a (plus B a) := (B.right a).choose_spec.2
private theorem ur (a : S) : m a (star B a) = a := ((ls B a) (some (star B a)) none).mpr (si B a)
private theorem ul (a : S) : m (plus B a) a = a := ((rs B a) _ (pi' B a)).mpr (pi' B a)
private theorem sEq {a b} (h : Lstar m a b) : star B a = star B b := by
  have aux {x y} (g : Lstar m x y) : m (star B y) (star B x) = star B y := ((ls B y) (some _) none).mp ((g (some _) none).mp (ur B x))
  exact (aux (fun s t => (h s t).symm)).symm.trans ((B.comm (si B a) (si B b)).trans (aux h))
private theorem pEq {a b} (h : Rtilde m a b) : plus B a = plus B b := by
  have aux {x y} (g : Rtilde m x y) : m (plus B x) (plus B y) = plus B y := ((rs B y) _ (pi' B x)).mp ((g _ (pi' B x)).mp (ul B x))
  exact (aux (fun e he => (h e he).symm)).symm.trans ((B.comm (pi' B b) (pi' B a)).trans (aux h))
private theorem sf {e} (he : m e e = e) : star B e = e := by
  have h := ((ls B e) (some e) none).mp he
  change m (star B e) e = star B e at h
  rw [B.comm (si B e) he,ur B e] at h; exact h.symm
private theorem pf {e} (he : m e e = e) : plus B e = e := by
  have h := ((rs B e) e he).mp he
  rw [B.comm he (pi' B e),ul B e] at h; exact h.symm
include B in
private theorem meetId {e f} (he : m e e = e) (hf : m f f = f) : m (m e f) (m e f) = m e f := by
  rw [← B.assoc,B.assoc e f e,B.comm hf he,← B.assoc,he,B.assoc,hf]
private theorem sProd (a b : S) : star B (m (star B a) b) = star B (m a b) := by
  apply Eq.symm; apply sEq B; intro v w
  have app (x : S) (s : Option S) : act m (m x b) s = m x (act m b s) := by cases s with | none => rfl | some z => exact B.assoc x b z
  simp only [app]; exact ls B a (some (act m b v)) (some (act m b w))
private theorem pProd (a b : S) : plus B (m a (plus B b)) = plus B (m a b) := (pEq B (B.cc (rs B b) a)).symm
private theorem restrP (e x : S) (he : m e e = e) : plus B (m e x) = m e (plus B x) := (pProd B e x).symm.trans (pf B (meetId B he (pi' B x)))
-- Only the two weak type A identities are added to GreenBase.
structure TypeA (B : GreenBase m) : Prop where
  moveR x e : m e e = e → m (plus B (m x e)) x = m x e
  moveL x e : m e e = e → m x (star B (m e x)) = m e x
variable (W : TypeA B) (G : Cg m) (hg : Good G)
private noncomputable def support : Support m := ⟨star B,si B,ur B,ls B,@B.comm⟩
include hg in
private theorem plusCompat {a b} (h : G.r a b) : G.r (plus B a) (plus B b) := by
  have fix {x y} (hxy : G.r x y) : G.r (m (plus B y) (plus B x)) (plus B x) := by
    have hh := G.comp (G.iseqv.refl (plus B y)) hxy; rw [ul B y] at hh
    exact (((tests_iff G).mpr hg).2 (rs B x) (plus B y) (by rw [pi' B y]; exact G.iseqv.refl _)).mp (G.iseqv.trans hh (G.iseqv.symm hxy))
  have h2 := fix (G.iseqv.symm h); rw [B.comm (pi' B a) (pi' B b)] at h2
  exact G.iseqv.trans (G.iseqv.symm (fix h)) h2
noncomputable def baseData (B : GreenBase m) (W : TypeA B) (G : Cg m) (hg : Good G) : Data S where
  m := m
  st := star B
  pl := plus B
  pi := G.r
  ist := si B
  ipl := pi' B
  unitR := ur B
  unitL := ul B
  moveR := W.moveR
  moveL := W.moveL
  symm := G.iseqv.symm
  trans := G.iseqv.trans
  normalR := fun a {_ _} _ _ h => plusCompat B G hg (G.comp (G.iseqv.refl a) h)
  normalL := fun a {_ _} _ _ h => star_compat G (support B) hg (G.comp h (G.iseqv.refl a))
def baseLaws : Laws (baseData B W G hg) where
  assoc := B.assoc
  comm := B.comm
  refl := fun _ => G.iseqv.refl _
  meet := fun h k => G.comp h k
  fix := sf B
  prodS := sProd B
  prodP := pProd B
  restrictS := fun a {_} he => (sProd B a _).symm.trans (sf B (meetId B (si B a) he))
theorem original_min_R (pg : AllP G) : let C := k (traceCg (baseLaws B W G hg)); Good (rMeet G) ∧ (∀ j, Rn (rMeet G) G j) ∧ TrEq (rMeet G) C ∧ (∀ V : Cg m, TrEq V C → Incl (rMeet G) V) ∧ ∀ V : Cg m, Good V → (∀ j, Rn V G j) → Incl (rMeet G) V := @gamma3_min_R S (baseData B W G hg) (baseLaws B W G hg) G hg pg (ls B) (rs B) (restrP B) (fun {_ _} _ _ => Iff.rfl)
noncomputable abbrev traceStep := traceCg (baseLaws B W G hg)
theorem traceStep_spec : Good (traceStep B W G hg) ∧ TrEq (traceStep B W G hg) G ∧ ∀ V : Cg m, TrEq V G → Incl (traceStep B W G hg) V := by
  let H := baseLaws B W G hg
  exact ⟨⟨fun h => sigma_good_L H h,fun h => sigma_good_R H (restrP B) h⟩,fun {_ _} he hf => sigma_trace H he hf,fun V v {_ _} h => lower_bound (baseData B W G hg) V.r V.iseqv V.comp (fun he hf z => (v he hf).mpr z) h⟩
theorem step_transfer (pg : AllP G) (j : Nat) : let T := traceStep B W G hg; (∀ x y, T.r (m x (PowerRepair.p m y (j+1))) (m x (PowerRepair.p m y j)) → G.r x y → (k T).r (m y y) y) ∧ (∀ V : Cg m, Good V → Qn G V j → Incl (k T) V) := by
  have v := integrated_transfer (baseLaws B W G hg) G hg pg (ls B) (rs B) (restrP B) (fun {_ _} _ _ => Iff.rfl) j
  exact ⟨v.2.1,fun V hv h {_ _} z => v.2.2 V hv h z⟩
include B hg in
theorem kernelStep_spec : Good (k G) ∧ (∀ x, Kernel (k G) x ↔ Kernel G x) ∧ ∀ V : Cg m, Good V → (∀ x, Kernel V x ↔ Kernel G x) → Incl (k G) V := by
  have z := minimum G (support B) hg
  exact ⟨z.1,z.2.1,fun V hv eq {_ _} h => z.2.2 V hv eq h⟩
include B W hg in
theorem kernelStep_P (pg : AllP G) : AllP (k G) := (k_preserves G (support B) (fun e x he => (W.moveL x e he).symm) hg pg).2
end ThesisAudit.KernelMeet
