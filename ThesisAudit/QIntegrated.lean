import ThesisAudit.QCondition
namespace ThesisAudit.KernelMeet
open TraceFormula PowerRepair
variable {S : Type u} {D : Data S} (H : Laws D)
def traceCg : Cg D.m where
  toSetoid := sigmaSetoid H
  comp := fun h k => (sigma_eqv H).trans (sigma_right H h _) (sigma_left H k _)
private theorem quotient_allP {m : S → S → S} (C : Cg m) (asc : ∀ a b c, m (m a b) c = m a (m b c))
    (two : ∀ x, C.r (m (m x x) x) (m x x) → C.r (m x x) x) : AllP C := by
  have qa : ∀ a b c, prod C (prod C a b) c = prod C a (prod C b c) := by
    intro a b c; induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
        induction c using Quotient.inductionOn with | _ c => exact congrArg (KernelMeet.q C) (asc a b c)
  have qt : ∀ z, prod C (prod C z z) z = prod C z z → prod C z z = z := by
    intro z; induction z using Quotient.inductionOn with | _ x => exact fun h => Quotient.sound (two x (Quotient.exact h))
  have pw (x : S) (j : Nat) : p (prod C) (KernelMeet.q C x) j = KernelMeet.q C (p m x j) := by
    induction j with | zero => rfl | succ j ih => simp only [p,ih]; rfl
  intro x j h; apply Quotient.exact
  apply all_of_two (prod C) qa qt (KernelMeet.q C x) j
  rw [pw,pw]; exact Quotient.sound h

theorem integrated_transfer (G : Cg D.m) (hg : Good G) (pg : AllP G)
    (ls : ∀ a, Lstar D.m a (D.st a)) (rs : ∀ a, Rtilde D.m a (D.pl a))
    (rp : ∀ e x, D.m e e = e → D.pl (D.m e x) = D.m e (D.pl x))
    (tr : ∀ {e f}, D.m e e = e → D.m f f = f → (D.pi e f ↔ G.r e f)) (j : Nat) :
    Good (k (traceCg H)) ∧ (∀ x y, (traceCg H).r (D.m x (p D.m y (j+1))) (D.m x (p D.m y j)) → G.r x y → (k (traceCg H)).r (D.m y y) y) ∧ ∀ B, Good B → Qn G B j → ∀ {a b}, (k (traceCg H)).r a b → B.r a b := by
  let A : Support D.m := ⟨D.st,D.ist,D.unitR,ls,@H.comm⟩
  have wa : ∀ e x, D.m e e = e → D.m e x = D.m x (A.st (D.m e x)) := fun e x he => (D.moveL x e he).symm
  have pc {a b} (h : G.r a b) : G.r (D.pl a) (D.pl b) := by
    have fix {x y} (hxy : G.r x y) : G.r (D.m (D.pl y) (D.pl x)) (D.pl x) := by
      have hh := G.comp (G.iseqv.refl (D.pl y)) hxy; rw [D.unitL] at hh
      exact (((tests_iff G).mpr hg).2 (rs x) (D.pl y) (by rw [D.ipl]; exact G.iseqv.refl _)).mp (G.iseqv.trans hh (G.iseqv.symm hxy))
    have h2 := fix (G.iseqv.symm h); rw [H.comm (D.ipl a) (D.ipl b)] at h2
    exact G.iseqv.trans (G.iseqv.symm (fix h)) h2
  have lp (y : S) (hy : G.r (D.m y y) y) : G.r y (D.pl y) := by
    have h := idempotent_lift G A wa hg hy
    have e := D.st y
    have fix : D.pl (D.st y) = D.st y := by
      have hz := (rs (D.st y) _ (D.ist y)).mp (D.ist y)
      rw [H.comm (D.ist y) (D.ipl _),D.unitL] at hz; exact hz.symm
    have hh := pc h; change G.r (D.pl y) (D.pl (D.st y)) at hh; rw [fix] at hh
    exact G.iseqv.trans h (G.iseqv.symm hh)
  have ht : Good (traceCg H) := ⟨fun h => sigma_good_L H h,fun h => sigma_good_R H rp h⟩
  have pt : AllP (traceCg H) := quotient_allP _ H.assoc (formula_two D G.r G.iseqv G.comp
    (star_compat G A hg) (fun h => pc h) tr (fun y h => ⟨G.iseqv.symm (idempotent_lift G A wa hg h),lp y h⟩) H.assoc
    (fun w y h => (ls w (some y) none).mp h) (fun y => pg y 1))
  exact least_Qn_transfer G (traceCg H) A H.assoc wa hg ht pg pt
    (lower_bound D G.r G.iseqv G.comp (fun he hf h => (tr he hf).mp h))
    (fun he hf h => (sigma_trace H he hf).mpr ((tr he hf).mpr h)) D.pl D.ipl D.unitL lp
    (trace_absorber H G _ (fun _ _ => Iff.rfl) (fun he hf h => (tr he hf).mp h)) j
theorem integrated_Qn (G : Cg D.m) (hg : Good G) (pg : AllP G)
    (ls : ∀ a, Lstar D.m a (D.st a)) (rs : ∀ a, Rtilde D.m a (D.pl a))
    (rp : ∀ e x, D.m e e = e → D.pl (D.m e x) = D.m e (D.pl x))
    (tr : ∀ {e f}, D.m e e = e → D.m f f = f → (D.pi e f ↔ G.r e f)) (j : Nat) :
    Good (k (traceCg H)) ∧ Qn G (k (traceCg H)) j ∧ ∀ B, Good B → Qn G B j → ∀ {a b}, (k (traceCg H)).r a b → B.r a b := by
  obtain ⟨hk,transfer,low⟩ := integrated_transfer H G hg pg ls rs rp tr j
  have gt : Good (traceCg H) := ⟨fun h => sigma_good_L H h,fun h => sigma_good_R H rp h⟩
  let A : Support D.m := ⟨D.st,D.ist,D.unitR,ls,@H.comm⟩
  exact ⟨hk,fun x y h xy => transfer x y ((minimum _ A gt).2.2 _ gt (fun _ => Iff.rfl) h) xy,low⟩
end ThesisAudit.KernelMeet
