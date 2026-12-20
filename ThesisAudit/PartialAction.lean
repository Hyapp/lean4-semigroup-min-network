import ThesisAudit.RepresentationAudit
namespace ThesisAudit.RepresentationAudit
open TraceFormula
variable {S : Type u} {D : Data S} (H : Laws D)
local infixl:70 " ⋆ " => D.m
include H in
private theorem idem {x y} (hx : x ⋆ x = x) (hy : y ⋆ y = y) : x ⋆ y ⋆ (x ⋆ y) = x ⋆ y := by rw [← H.assoc,H.assoc x y x,H.comm hy hx,← H.assoc,hx,H.assoc,hy]
def meet (x y : E D) : E D := ⟨x.val ⋆ y.val,idem H x.property y.property⟩
private theorem diag {U : Type u} {m : U → U → U} {a b : U} (ha : m a a = a) (hb : m b b = b) (comm : m a b = m b a) : (Lstar m a b ↔ a = b) ∧ (Rtilde m a b ↔ a = b) := by
  constructor
  · constructor
    · intro h; have i : m a b = a := (h (some b) none).mpr hb
      have j : m b a = b := (h (some a) none).mp ha
      exact i.symm.trans (comm.trans j)
    · rintro rfl; exact fun _ _ => Iff.rfl
  · constructor
    · intro h; exact ((h b hb).mpr hb).symm.trans (comm.symm.trans ((h a ha).mp ha))
    · rintro rfl; exact fun _ _ => Iff.rfl

theorem restriction (x y : E D) : (Lstar (meet H) x y ↔ Lstar D.m x.val y.val) ∧ (Rtilde (meet H) x y ↔ Rtilde D.m x.val y.val) := by
  have c := H.comm x.property y.property
  have i := diag (m:=meet H) (a:=x) (b:=y) (Subtype.ext x.property) (Subtype.ext y.property) (Subtype.ext c)
  have o := diag x.property y.property c
  have sub : x = y ↔ x.val = y.val := ⟨congrArg Subtype.val,Subtype.ext⟩
  exact ⟨i.1.trans (sub.trans o.1.symm),i.2.trans (sub.trans o.2.symm)⟩
variable (rp : ∀ (e x : S), D.m e e = e → D.pl (D.m e x) = D.m e (D.pl x))
-- Domains in E of alpha and beta. Outputs are the total maps rho and lam.
def ADom (a : S) (x : E D) := x.val ⋆ D.pl a = x.val
def BDom (a : S) (x : E D) := D.st a ⋆ x.val = x.val
include H rp in
theorem inverse_tests (a : S) (x : E D) :
    (lam a (rho a x)).val = x.val ⋆ D.pl a ∧ (rho a (lam a x)).val = D.st a ⋆ x.val := by
  constructor
  · change D.pl (a ⋆ D.st (x.val ⋆ a)) = _; rw [D.moveL _ _ x.property,rp _ _ x.property]
  · change D.st (D.pl (a ⋆ x.val) ⋆ a) = _; rw [D.moveR _ _ x.property,H.restrictS _ x.property]
include H rp in
theorem project (a : S) (x : E D) :
    (ADom a (rho (D.pl a) x) ∧ rho a (rho (D.pl a) x) = rho a x) ∧
    (BDom a (lam (D.st a) x) ∧ lam a (lam (D.st a) x) = lam a x) := by
  have r : (rho (D.pl a) x).val = x.val ⋆ D.pl a := H.fix (idem H x.property (D.ipl _))
  have l : (lam (D.st a) x).val = D.st a ⋆ x.val := by
    change D.pl (D.st a ⋆ x.val) = _; rw [rp _ _ (D.ist a)]
    have eq := rp x.val x.val x.property; rw [x.property,H.comm x.property (D.ipl _),D.unitL] at eq; rw [eq]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · unfold ADom; rw [r,H.assoc,D.ipl]
  · exact congrFun ((rho_mul H (D.pl a) a).symm.trans (congrArg (rho (D:=D)) (D.unitL a))) x
  · unfold BDom; rw [l,← H.assoc,D.ist]
  · exact congrFun ((lam_mul H a (D.st a)).symm.trans (congrArg (lam (D:=D)) (D.unitR a))) x
include H rp in
theorem domains (a b : S) (x : E D) :
    (ADom (a ⋆ b) x ↔ ADom a x ∧ ADom b (rho a x)) ∧
    (BDom (a ⋆ b) x ↔ BDom b x ∧ BDom a (lam b x)) := by
  have imR (u : S) (v : E D) : BDom u (rho u v) := by
    unfold BDom; change D.st u ⋆ D.st (v.val ⋆ u) = _
    rw [H.comm (D.ist _) (D.ist _),← H.restrictS _ (D.ist u),H.assoc,D.unitR]; rfl
  have imL (u : S) (v : E D) : ADom u (lam u v) := by
    unfold ADom; change D.pl (u ⋆ v.val) ⋆ D.pl u = _
    rw [H.comm (D.ipl _) (D.ipl _),← rp _ _ (D.ipl u),← H.assoc,D.unitL]; rfl
  have ar (u : S) (v : E D) : ADom u v ↔ lam u (rho u v) = v := by
    unfold ADom; rw [← (inverse_tests H rp u v).1]; exact ⟨Subtype.ext,congrArg Subtype.val⟩
  have br (u : S) (v : E D) : BDom u v ↔ rho u (lam u v) = v := by
    unfold BDom; rw [← (inverse_tests H rp u v).2]; exact ⟨Subtype.ext,congrArg Subtype.val⟩
  have clip (u v : S) (y : E D) (hy : BDom u y) : BDom u (lam v (rho v y)) := by
    unfold BDom at *; rw [(inverse_tests H rp v y).1,← H.assoc,hy]
  have clip' (u v : S) (y : E D) (hy : ADom u y) : ADom u (rho v (lam v y)) := by
    unfold ADom at *; rw [(inverse_tests H rp v y).2,H.assoc,hy]
  constructor
  · rw [ar,lam_mul H,rho_mul H]; simp only [Function.comp_apply]
    constructor
    · intro h; refine ⟨h ▸ imL a _,(ar _ _).mpr ?_⟩
      exact (congrArg (rho a) h).symm.trans ((br a _).mp (clip a b _ (imR a x))) |>.symm
    · rintro ⟨ha,hb⟩; rw [(ar _ _).mp hb,(ar _ _).mp ha]
  · rw [br,lam_mul H,rho_mul H]; simp only [Function.comp_apply]
    constructor
    · intro h; refine ⟨h ▸ imR b _,(br _ _).mpr ?_⟩
      exact (congrArg (lam b) h).symm.trans ((ar b _).mp (clip' b a _ (imL b x))) |>.symm
    · rintro ⟨hb,ha⟩; rw [(br _ _).mp ha,(br _ _).mp hb]
end ThesisAudit.RepresentationAudit
