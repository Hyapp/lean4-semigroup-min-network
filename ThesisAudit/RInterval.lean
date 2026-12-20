import ThesisAudit.IndexShift
namespace ThesisAudit.KernelMeet
open TraceFormula
variable {S : Type u} {D : Data S} (H : Laws D)
theorem R_interval (G B : Cg D.m) (hg : Good G) (pg : AllP G)
    (ls : ∀ a, Lstar D.m a (D.st a)) (rs : ∀ a, Rtilde D.m a (D.pl a))
    (rp : ∀ e x, D.m e e = e → D.pl (D.m e x) = D.m e (D.pl x))
    (tr : ∀ {e f}, D.m e e = e → D.m f f = f → (D.pi e f ↔ G.r e f))
    (lo : Incl (rMeet G) B) (hi : Incl B (traceCg H)) : ∀ j, Rn B G j := by
  let C := k (traceCg H)
  let A : Support D.m := ⟨D.st,D.ist,D.unitR,ls,@H.comm⟩
  have trace := (gamma3_min_R H G hg pg ls rs rp tr).2.2.1
  intro j x y h xy e he
  obtain ⟨gc,transfer,_⟩ := integrated_transfer H G hg pg ls rs rp tr j
  have hy := idempotent_lift C A (fun f z hf => (D.moveL z f hf).symm) gc (transfer x y (hi h) xy)
  change C.r y (D.st y) at hy
  have h1 := C.comp (C.iseqv.refl e) hy
  have h2 := C.comp hy (C.iseqv.refl e)
  rw [H.comm he (D.ist y)] at h1
  have hs := star_compat C A gc (C.iseqv.trans h1 (C.iseqv.symm h2))
  have h3 := (trace (D.ist _) (D.ist _)).mpr hs
  have hh := B.comp (B.iseqv.refl y) (lo h3)
  change B.r (D.m y (D.st (D.m e y))) (D.m y (D.st (D.m y e))) at hh
  rwa [D.moveL y e he,H.restrictS y he,← H.assoc,D.unitR] at hh
-- Paper proposition Rn_eq_R (all three clauses, as two equivalences).
theorem R_interval_iff (G B : Cg D.m) (hg : Good G) (pg : AllP G) (hb : Good B)
    (ls : ∀ a, Lstar D.m a (D.st a)) (rs : ∀ a, Rtilde D.m a (D.pl a))
    (rp : ∀ e x, D.m e e = e → D.pl (D.m e x) = D.m e (D.pl x))
    (tr : ∀ {e f}, D.m e e = e → D.m f f = f → (D.pi e f ↔ G.r e f))
    (hi : Incl B (traceCg H)) : ((∀ j, Rn B G j) ↔ ∃ j, Rn B G j) ∧ ((∃ j, Rn B G j) ↔ Incl (rMeet G) B) := by
  have bg : Incl B G := fun {_ _} h => lower_bound D G.r G.iseqv G.comp (fun he hf z => (tr he hf).mp z) (hi h)
  have all : (∃ j, Rn B G j) → ∀ j, Rn B G j := fun ⟨_,h⟩ => R_fixed_to_all G B H.assoc bg pg h
  exact ⟨⟨fun h => ⟨0,h 0⟩,all⟩,⟨fun h => (rMeet_spec G).2.2 B hb (all h), fun h => ⟨0,R_interval H G B hg pg ls rs rp tr h hi 0⟩⟩⟩
end ThesisAudit.KernelMeet
