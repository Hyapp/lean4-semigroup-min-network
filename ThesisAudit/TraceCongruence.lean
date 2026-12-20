import ThesisAudit.TraceFormula
namespace ThesisAudit.TraceFormula
variable {S : Type u} {D : Data S}
structure Laws (D : Data S) : Prop where
  assoc a b c : D.m (D.m a b) c = D.m a (D.m b c)
  comm {e f} : D.m e e = e → D.m f f = f → D.m e f = D.m f e
  refl {e} : D.m e e = e → D.pi e e
  meet {e f g h} : D.pi e f → D.pi g h → D.pi (D.m e g) (D.m f h)
  fix {e} : D.m e e = e → D.st e = e
  prodS a b : D.st (D.m (D.st a) b) = D.st (D.m a b)
  prodP a b : D.pl (D.m a (D.pl b)) = D.pl (D.m a b)
  restrictS a {e} : D.m e e = e → D.st (D.m a e) = D.m (D.st a) e
variable (H : Laws D)
include H
local infixl:70 " ⋆ " => D.m
private theorem swap (x : S) {e f} (he : e ⋆ e = e) (hf : f ⋆ f = f) : x ⋆ e ⋆ f = x ⋆ f ⋆ e := by rw [H.assoc, H.comm he hf, ← H.assoc]
private theorem idemMeet {e f} (he : e ⋆ e = e) (hf : f ⋆ f = f) : (e ⋆ f) ⋆ (e ⋆ f) = e ⋆ f := by rw [← H.assoc, swap H e hf he, he, H.assoc, hf]
theorem sigma_eqv : Equivalence (Right D) := by
  constructor
  · intro a; exact ⟨H.refl (D.ist a), D.st a,D.ist a,H.refl (D.ist a),rfl⟩
  · rintro a b ⟨hab,e,he,ha,hw⟩; exact ⟨D.symm hab,e,he,D.trans ha hab,hw.symm⟩
  · rintro a b c ⟨hab,e,he,ha,hw⟩ ⟨hbc,f,hf,hb,hv⟩
    have hπ := H.meet ha (D.trans hb (D.symm hab)); rw [D.ist] at hπ
    refine ⟨D.trans hab hbc,e ⋆ f,idemMeet H he hf,hπ,?_⟩
    rw [← H.assoc, hw, swap H b he hf, hv, swap H c hf he,H.assoc]
theorem sigma_right {a b} (h : Right D a b) (c : S) : Right D (a ⋆ c) (b ⋆ c) := by
  obtain ⟨hab,e,he,ha,hw⟩ := h
  have h1 := D.normalL c he (D.ist a) ha
  have h2 := D.normalL c he (D.ist b) (D.trans ha hab)
  rw [H.prodS] at h1 h2
  refine ⟨D.trans (D.symm h1) h2,_,D.ist _,h1,?_⟩
  rw [H.assoc, H.assoc, D.moveL c e he, ← H.assoc, ← H.assoc, hw]
theorem sigma_left {a b} (h : Right D a b) (c : S) : Right D (c ⋆ a) (c ⋆ b) := by
  obtain ⟨hab,f,hf,ha,hw⟩ := (witnesses D a b).mp h
  have h1 := D.normalR c hf (D.ipl a) ha
  have h2 := D.normalR c hf (D.ipl b) (D.trans ha hab)
  rw [H.prodP] at h1 h2
  apply (witnesses D _ _).mpr
  refine ⟨D.trans (D.symm h1) h2,_,D.ipl _,h1,?_⟩
  rw [← H.assoc, ← H.assoc, D.moveR c f hf,H.assoc,H.assoc,hw]
theorem sigma_trace {e f} (he : e ⋆ e = e) (hf : f ⋆ f = f) : Right D e f ↔ D.pi e f := by
  constructor
  · intro h; simpa only [H.fix he,H.fix hf] using h.1
  · intro h; have hp := H.meet (H.refl he) (D.symm h); rw [he] at hp
    refine ⟨by simpa only [H.fix he,H.fix hf] using h,e ⋆ f,idemMeet H he hf,by simpa only [H.fix he] using hp,?_⟩
    rw [← H.assoc, he, ← H.assoc, H.comm hf he, H.assoc, hf]
-- Explicit idempotent representative, without any goodness hypothesis.
theorem sigma_lift {x} (h : Right D (x ⋆ x) x) : ∃ w, w ⋆ w = w ∧ Right D x w := by
  obtain ⟨hs,e,he,hπ,hw⟩ := h
  have hξ := D.trans hπ hs
  let w := x ⋆ e
  have hwe : w ⋆ e = w := by dsimp [w]; rw [H.assoc,he]
  have hwx : w ⋆ x = w := by
    have h2 := D.moveR x e he
    have h3 := D.moveR (x ⋆ x) e he
    rw [hw] at h3
    calc
      w ⋆ x = (D.pl w ⋆ x) ⋆ x := congrArg (fun v => v ⋆ x) h2.symm
      _ = w := (H.assoc _ _ _).trans h3
  have hi : w ⋆ w = w := by change w ⋆ (x ⋆ e) = w; rw [← H.assoc,hwx,hwe]
  have hp := H.meet (H.refl (D.ist x)) hξ
  rw [D.ist] at hp
  refine ⟨w,hi, D.symm ?_, e,he,hξ,hwe.symm⟩
  change D.pi (D.st (x ⋆ e)) (D.st x); rwa [H.restrictS x he]
-- R~ is tested against *all quotient idempotents*, represented by q with q² σ q.
theorem quotient_left_fixers (restrictP : ∀ e x, e ⋆ e = e → D.pl (e ⋆ x) = e ⋆ D.pl x)
    {a b} (same : D.pl a = D.pl b) {q} (hq : Right D (q ⋆ q) q) :
    Right D (q ⋆ a) a ↔ Right D (q ⋆ b) b := by
  obtain ⟨e,he,hqe⟩ := sigma_lift H hq
  have E := sigma_eqv H
  have changeRep (x : S) : Right D (q ⋆ x) x ↔ Right D (e ⋆ x) x :=
    ⟨fun h => E.trans (E.symm (sigma_right H hqe x)) h, E.trans (sigma_right H hqe x)⟩
  have transfer (x y : S) (hxy : D.pl x = D.pl y) (hx : Right D (e ⋆ x) x) : Right D (e ⋆ y) y := by
    have hp := ((witnesses D _ _).mp hx).1
    rw [restrictP e x he, hxy] at hp
    have h := sigma_right H ((sigma_trace H (idemMeet H he (D.ipl y)) (D.ipl y)).mpr hp) y
    rwa [H.assoc, D.unitL] at h
  exact (changeRep a).trans ((Iff.intro (transfer a b same) (transfer b a same.symm)).trans (changeRep b).symm)
end ThesisAudit.TraceFormula
