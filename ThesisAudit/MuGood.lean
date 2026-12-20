import ThesisAudit.MuCongruence
namespace ThesisAudit.KernelMeet
open TraceFormula
variable {S : Type u} {D : Data S} (H : Laws D)
local infixl:70 " ⋆ " => D.m
variable (rp : ∀ (e x : S), D.m e e = e → D.pl (D.m e x) = D.m e (D.pl x))
include H rp in
private theorem strip (a s t : S) (h : SameAction D (a ⋆ s) (a ⋆ t)) : SameAction D (D.st a ⋆ s) (D.st a ⋆ t) := by
  have pull (v : S) : D.st (D.pl (a ⋆ v) ⋆ a) = D.pl (D.st a ⋆ v) := by
    rw [← H.prodP a v, D.moveR a (D.pl v) (D.ipl v),H.restrictS a (D.ipl v),rp _ _ (D.ist a)]
  have plusEq {u v : S} (hh : SameAction D (a ⋆ u) (a ⋆ v)) : D.pl (D.st a ⋆ u) = D.pl (D.st a ⋆ v) := by rw [← pull,← pull,hh.2.1]
  refine ⟨(H.prodS a s).trans (h.1.trans (H.prodS a t).symm),plusEq h,?_⟩
  intro e he; constructor
  · have hh := (h.2.2 (D.pl (a ⋆ e)) (D.ipl _)).1
    rw [← H.assoc,← H.assoc,D.moveR a e he,← H.prodS (a ⋆ e) s,← H.prodS (a ⋆ e) t,H.restrictS a he,H.comm (D.ist a) he,H.assoc,H.assoc] at hh
    exact hh
  · have hh := mu_right H h e
    change SameAction D ((a ⋆ s) ⋆ e) ((a ⋆ t) ⋆ e) at hh
    rw [H.assoc,H.assoc] at hh
    rw [H.assoc,H.assoc]; exact plusEq hh
include H rp in
private theorem strip1 (a : S) (s t : Option S) (h : SameAction D (act D.m a s) (act D.m a t)) : SameAction D (act D.m (D.st a) s) (act D.m (D.st a) t) := by
  have bridge (x : S) (hx : x ⋆ D.st a = x) (v : Option S) : act D.m x v = x ⋆ v.getD (D.st a) := by cases v with | none => exact hx.symm | some _ => rfl
  rw [bridge a (D.unitR a) s,bridge a (D.unitR a) t] at h
  rw [bridge _ (D.ist a) s,bridge _ (D.ist a) t]; exact strip H rp _ _ _ h

include rp in
theorem mu_good : Good (muCg H) := by
  apply (tests_iff _).mp
  have transfer {a b : S} (hl : Lstar D.m a b) (s t : Option S) (h : SameAction D (act D.m a s) (act D.m a t)) : SameAction D (act D.m b s) (act D.m b t) := by
    have hs : D.st a = D.st b := by
      have hy := (hl (some (D.st a)) none).mp (D.unitR a)
      have hx := (hl (some (D.st b)) none).mpr (D.unitR b)
      change b ⋆ D.st a = b at hy; change a ⋆ D.st b = a at hx
      exact ((congrArg D.st hx).symm.trans (H.restrictS a (D.ist b))).trans ((H.comm (D.ist a) (D.ist b)).trans ((H.restrictS b (D.ist a)).symm.trans (congrArg D.st hy)))
    have hh := strip1 H rp a s t h; rw [hs] at hh
    have back (v : Option S) : b ⋆ act D.m (D.st b) v = act D.m b v := by cases v with | none => exact D.unitR b | some x => exact (H.assoc _ _ _).symm.trans (congrArg (fun z => z ⋆ x) (D.unitR b))
    have k := mu_left H hh b; rwa [back,back] at k
  constructor
  · intro a b h s t; exact ⟨transfer h s t,transfer (fun v w => (h v w).symm) s t⟩
  · intro a b hr q hq
    have E := (muCg H).iseqv
    have hstrip := strip1 H rp q (some q) none hq
    change SameAction D (D.st q ⋆ q) (D.st q) at hstrip
    have heq : D.st q ⋆ q = q := by rw [← D.moveL q (D.st q) (D.ist q),hstrip.1,H.fix (D.ist q),D.unitR]
    rw [heq] at hstrip
    have tr {x y : S} (r : Rtilde D.m x y) (hx : SameAction D (q ⋆ x) x) : SameAction D (q ⋆ y) y := by
      have h1 := E.trans (E.symm (mu_right H hstrip x)) hx
      change SameAction D (D.st q ⋆ x) x at h1
      have z := h1.2.1; rw [rp _ _ (D.ist q)] at z
      have fix : D.st q ⋆ x = x := by calc
        _ = D.st q ⋆ (D.pl x ⋆ x) := congrArg (fun v => D.st q ⋆ v) (D.unitL x).symm
        _ = _ := by rw [← H.assoc,z,D.unitL]
      have k := mu_right H hstrip y; rw [(r _ (D.ist q)).mp fix] at k; exact k
    exact ⟨tr hr,tr (fun e he => (hr e he).symm)⟩
include rp in
theorem integrated_K (G : Cg D.m) (ls : ∀ a, Lstar D.m a (D.st a))
    (tr : ∀ {e f}, e ⋆ e = e → f ⋆ f = f → D.pi e f → G.r e f)
    (hk : StrongK (D:=D) G) {e f} (he : e ⋆ e = e) (hf : f ⋆ f = f)
    (hef : (k (traceCg H)).r e f) : e = f :=
  k_separates H G ls rp tr hk (muCg H) (mu_good H rp) (fun _ _ => Iff.rfl) he hf hef
end ThesisAudit.KernelMeet
