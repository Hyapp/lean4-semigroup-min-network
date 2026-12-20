import ThesisAudit.GreenFoundation
namespace ThesisAudit.KernelMeet
variable {S : Type u} {m : S → S → S}
structure NormalSub (st pl : S → S) (N : S → Prop) : Prop where
  full : ∀ e, m e e = e → N e
  closed : ∀ {x y}, N x → N y → N (m x y)
  insert : ∀ x y n, N n → N (m x y) → N (m (m x n) y)
  remove : ∀ x y n, N n → N (m (m x n) y) → N (m (m x (st n)) y) ∧ N (m (m x (pl n)) y)
variable (B : GreenBase m) (W : TypeA B) (G : Cg m) (hg : Good G)
include W hg in
theorem kernel_normal : NormalSub (m:=m) (star B) (plus B) (Kernel G) := by
  let D := baseData B W G hg
  have unit (x : S) : m (D.pl x) x = x := D.unitL x
  have sat {a b : S} (h : G.r a b) : Kernel G a → Kernel G b := by
    rintro ⟨e,he,k⟩; exact ⟨e,he,G.iseqv.trans (G.iseqv.symm h) k⟩
  have full (e : S) (he : m e e = e) : Kernel G e := ⟨e,he,G.iseqv.refl e⟩
  have closed {a b : S} (ha : Kernel G a) (hb : Kernel G b) : Kernel G (m a b) := by
    obtain ⟨e,he,ae⟩ := ha; obtain ⟨f,hf,bf⟩ := hb
    refine ⟨m e f, ?_,G.comp ae bf⟩
    rw [← B.assoc,B.assoc e f e,B.comm hf he,← B.assoc,he,B.assoc,hf]
  refine ⟨full,@closed,?_,?_⟩
  · intro x y n hn hxy; obtain ⟨e,he,hn⟩ := hn
    have h := closed hxy (full _ (D.ist (m e y)))
    have h' : m (m x y) (D.st (m e y)) = m (m x e) y := (B.assoc _ _ _).trans ((congrArg (m x) (W.moveL y e he)).trans (B.assoc _ _ _).symm)
    rw [h'] at h
    exact sat (G.comp (G.comp (G.iseqv.refl x) (G.iseqv.symm hn)) (G.iseqv.refl y)) h
  · intro x y n hn h; obtain ⟨e,he,hn⟩ := hn

    -- Use the actual support, not an arbitrary choice for A.
    let A' : Support m := ⟨D.st,D.ist,D.unitR,fun a => (B.left a).choose_spec.2,@B.comm⟩
    have sn : G.r n (D.st n) := (canonical G A' hg n).mp ⟨e,he,hn⟩
    have R (a : S) : TraceFormula.Rtilde m a (D.pl a) := (B.right a).choose_spec.2
    have fix {a b} (hab : G.r a b) : G.r (m (D.pl b) (D.pl a)) (D.pl a) := by
      have z := G.comp (G.iseqv.refl (D.pl b)) hab; rw [unit] at z
      exact (((tests_iff G).mpr hg).2 (R a) (D.pl b) (by have eq : m (D.pl b) (D.pl b) = D.pl b := D.ipl b; rw [eq]; exact G.iseqv.refl _)).mp (G.iseqv.trans z (G.iseqv.symm hab))
    have za := fix hn; have zb := fix (G.iseqv.symm hn); rw [B.comm (D.ipl n) (D.ipl e)] at zb
    have pe := (R e e he).mp he; rw [B.comm he (D.ipl e),unit] at pe
    have ep := G.iseqv.trans (G.iseqv.symm zb) za; rw [← pe] at ep; have pn := G.iseqv.trans hn ep
    exact ⟨sat (G.comp (G.comp (G.iseqv.refl x) sn) (G.iseqv.refl y)) h,sat (G.comp (G.comp (G.iseqv.refl x) pn) (G.iseqv.refl y)) h⟩
end ThesisAudit.KernelMeet
