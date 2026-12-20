import ThesisAudit.KernelClosure
namespace ThesisAudit.KernelMeet
open TraceFormula
variable {S : Type u} {D : Data S} (H : Laws D)
local infixl:70 " ⋆ " => D.m
include H in
private theorem idemProd {e f} (he : e ⋆ e = e) (hf : f ⋆ f = f) : (e ⋆ f) ⋆ (e ⋆ f) = e ⋆ f := by rw [← H.assoc,H.assoc e f e,H.comm hf he,← H.assoc,he,H.assoc,hf]
include H in
theorem trace_kernel_right (a : S) : Kernel (traceCg H) a ↔ ∃ e, e ⋆ e = e ∧ D.pi e (D.st a) ∧ a ⋆ e = e := by
  constructor
  · rintro ⟨d,hd,h⟩; obtain ⟨p,e,he,q,hw⟩ := h
    rw [H.fix hd] at p
    have z := H.meet (D.symm p) q; rw [D.ist] at z
    refine ⟨d ⋆ e,idemProd H hd he,z,?_⟩
    rw [H.comm hd he,← H.assoc,hw,H.assoc,H.comm he hd,← H.assoc,hd]
  · rintro ⟨e,he,q,h⟩
    refine ⟨e,he,?_,e,he,q,h.trans he.symm⟩
    rw [H.fix he]; exact D.symm q
include H in
theorem trace_kernel_left (rs : ∀ x, Rtilde D.m x (D.pl x)) (a : S) : Kernel (traceCg H) a ↔ ∃ f, f ⋆ f = f ∧ D.pi f (D.pl a) ∧ f ⋆ a = f := by
  have fix {e} (he : e ⋆ e = e) : D.pl e = e := by
    have z := (rs e e he).mp he; rw [H.comm he (D.ipl e),D.unitL] at z; exact z.symm
  constructor
  · rintro ⟨d,hd,h⟩; obtain ⟨p,f,hf,q,hw⟩ := (witnesses D a d).mp h
    rw [fix hd] at p
    have z := H.meet q (D.symm p); rw [D.ipl] at z
    refine ⟨f ⋆ d,idemProd H hf hd,z,?_⟩
    rw [H.comm hf hd,H.assoc,hw,← H.assoc,H.comm hd hf,H.assoc,hd]
  · rintro ⟨f,hf,q,h⟩
    refine ⟨f,hf,(witnesses D a f).mpr ⟨?_,f,hf,q,h.trans hf.symm⟩⟩
    rw [fix hf]; exact D.symm q

theorem chapter4_three {m : S → S → S} (B : GreenBase m) (W : TypeA B) (G : Cg m) (hg : Good G) (a : S) :
    (Kernel (traceStep B W G hg) a ↔ ∃ e, m e e = e ∧ G.r e (star B a) ∧ m a e = e) ∧
    (Kernel (traceStep B W G hg) a ↔ ∃ f, m f f = f ∧ G.r f (plus B a) ∧ m f a = f) :=
  ⟨trace_kernel_right (baseLaws B W G hg) a,trace_kernel_left (baseLaws B W G hg) (fun x => (B.right x).choose_spec.2) a⟩
end ThesisAudit.KernelMeet
