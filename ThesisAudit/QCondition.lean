import ThesisAudit.KernelPower
namespace ThesisAudit.KernelMeet
open TraceFormula PowerRepair
variable {S : Type u} {m : S → S → S}
def Qn (G B : Cg m) (j : Nat) := ∀ x y, B.r (m x (p m y (j+1))) (m x (p m y j)) → G.r x y → B.r (m y y) y
-- j indexes exponent j+1, hence includes the boundary n=1.
private theorem prepend (assoc : ∀ x y z, m (m x y) z = m x (m y z)) (y : S) (j : Nat) : m y (p m y j) = p m y (j+1) := by
  induction j with | zero => rfl | succ j ih => change m y (m (p m y j) y) = m (p m y (j+1)) y; rw [← assoc,ih]
private theorem absorb (assoc : ∀ x y z, m (m x y) z = m x (m y z)) {e y : S} (h : m e y = e) (j : Nat) : m e (p m y j) = e := by
  induction j with | zero => exact h | succ j ih => change m e (m (p m y j) y) = e; rw [← assoc,ih,h]
variable (G T : Cg m) (A : Support m)
-- T=gamma_t. Record precisely the earlier-chapter interfaces used here.
theorem least_Qn_transfer (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (wa : ∀ e x, m e e = e → m e x = m x (A.st (m e x)))
    (hg : Good G) (ht : Good T) (pg : AllP G) (pt : AllP T)
    (sub : ∀ {a b}, T.r a b → G.r a b)
    (tr : ∀ {e f}, m e e = e → m f f = f → G.r e f → T.r e f)
    (pl : S → S) (ip : ∀ y, m (pl y) (pl y) = pl y) (unit : ∀ y, m (pl y) y = y)
    (liftPlus : ∀ y, G.r (m y y) y → G.r y (pl y))
    (wit : ∀ y, Kernel T y → ∃ e, G.r e y ∧ m e y = e) (j : Nat) :
    Good (k T) ∧ (∀ x y, T.r (m x (p m y (j+1))) (m x (p m y j)) → G.r x y → (k T).r (m y y) y) ∧ ∀ B, Good B → Qn G B j → ∀ {a b}, (k T).r a b → B.r a b := by
  obtain ⟨hk,ker,kmin⟩ := minimum T A ht
  have kt := @kmin T ht (fun _ => Iff.rfl)
  refine ⟨hk,?_,?_⟩
  · intro x y hT xy

    have E := G.iseqv
    have hgstep := E.trans (E.symm (G.comp xy (E.refl (p m y (j+1))))) (E.trans (sub hT) (G.comp xy (E.refl (p m y j))))
    simp only [prepend assoc] at hgstep
    have hy := pg y (j+1) hgstep
    have hsup := tr (A.idem x) (ip y) (E.trans (star_compat G A hg xy) (E.trans (E.symm (idempotent_lift G A wa hg hy)) (liftPlus y hy)))
    have hc := (((tests_iff T).mpr ht).1 (A.green x) (some (p m y (j+1))) (some (p m y j))).mp hT
    have keep (i : Nat) : m (pl y) (p m y i) = p m y i := by
      induction i with | zero => exact unit y | succ i ih => change m (pl y) (m (p m y i) y) = _; rw [← assoc,ih]; rfl
    have conv (i : Nat) := T.comp hsup (T.iseqv.refl (p m y i))
    simp only [keep] at conv
    have hs := T.iseqv.trans (T.iseqv.symm (conv (j+1))) (T.iseqv.trans hc (conv j))
    exact square_of_kernel _ ((ker y).mpr ⟨_,A.idem y,idempotent_lift T A wa ht (pt y j hs)⟩)
  · intro B hb qb
    let F : Bool → Cg m := fun i => if i then B else T
    let M := meet F
    have gm : Good M := meet_good F (fun i => by cases i <;> first | exact ht | exact hb)
    have km (y : S) : Kernel M y ↔ Kernel T y := by
      constructor
      · rintro ⟨e,he,h⟩; exact ⟨e,he,h false⟩
      · intro h; obtain ⟨e,hey,ha⟩ := wit y h
        have hB := qb e y (by rw [absorb assoc ha,absorb assoc ha]; exact B.iseqv.refl _) hey
        refine ⟨_,A.idem y,?_⟩; intro i; cases i with
        | false => exact (canonical T A ht y).mp h
        | true => exact idempotent_lift B A wa hb hB
    intro a b h; exact kmin M gm km h true
theorem least_Qn (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (wa : ∀ e x, m e e = e → m e x = m x (A.st (m e x)))
    (hg : Good G) (ht : Good T) (pg : AllP G) (pt : AllP T)
    (sub : ∀ {a b}, T.r a b → G.r a b)
    (tr : ∀ {e f}, m e e = e → m f f = f → G.r e f → T.r e f)
    (pl : S → S) (ip : ∀ y, m (pl y) (pl y) = pl y) (unit : ∀ y, m (pl y) y = y)
    (liftPlus : ∀ y, G.r (m y y) y → G.r y (pl y))
    (wit : ∀ y, Kernel T y → ∃ e, G.r e y ∧ m e y = e) (j : Nat) :
    Good (k T) ∧ Qn G (k T) j ∧ ∀ B, Good B → Qn G B j → ∀ {a b}, (k T).r a b → B.r a b := by
  obtain ⟨hk,transfer,minimal⟩ := least_Qn_transfer G T A assoc wa hg ht pg pt sub tr pl ip unit liftPlus wit j
  have le := (minimum T A ht).2.2
  exact ⟨hk,fun x y h xy => transfer x y (le T ht (fun _ => Iff.rfl) h) xy,minimal⟩
-- Discharge the absorption interface for the chapter-4 relation itself.
theorem trace_absorber {D : Data S} (H : Laws D) (G T : Cg D.m)
    (formula : ∀ a b, T.r a b ↔ Right D a b)
    (trace : ∀ {e f}, D.m e e = e → D.m f f = f → D.pi e f → G.r e f)
    (y : S) (h : Kernel T y) : ∃ e, G.r e y ∧ D.m e y = e := by
  obtain ⟨d,hd,hyd⟩ := h
  obtain ⟨_,f,hf,hπ,hw⟩ := (witnesses D y d).mp ((formula y d).mp hyd)
  refine ⟨D.m f d,?_,?_⟩
  · have hh := G.comp (trace hf (D.ipl y) hπ) (G.iseqv.refl y)
    rwa [D.unitL,hw] at hh
  · calc
      D.m (D.m f d) y = D.m d (D.m f y) := by rw [H.comm hf hd,H.assoc]
      _ = D.m f d := by rw [hw,← H.assoc,H.comm hd hf,H.assoc,hd]
end ThesisAudit.KernelMeet
