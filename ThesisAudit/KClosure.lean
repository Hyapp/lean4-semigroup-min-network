import ThesisAudit.KFamily
namespace ThesisAudit.KernelMeet.KFamily
open TraceFormula TauAudit
variable {S : Type u} {m : S → S → S} (B : GreenBase m) (W : TypeA B) (G : Cg m) (hg : Good G) (hk : KLaw G)
local infixl:70 " ⋆ " => m
inductive Special : S → S → Prop where
  | gen (x y n v e : S) : fiber G e n → fiber G e v → Special (x ⋆ n ⋆ y) (x ⋆ v ⋆ y)
include B in
private theorem pad {e n} (h : fiber G e n) (l r : Option S) :
    ctx m l r n = l.getD e ⋆ n ⋆ r.getD e := by
  have L : e ⋆ n = n := (h.2.1.2 _ h.1).mpr h.1
  have R : n ⋆ e = n := (h.2.1.1 (some e) none).mpr h.1
  cases l <;> cases r <;> simp only [ctx,act,Option.elim,Option.getD,L,B.assoc,R]
noncomputable abbrev t := traceStep B W G hg
noncomputable abbrev td := baseData B W (t B W G hg) (traceStep_spec B W G hg).1
include hk in
theorem special_eq : Special G = Tau (td B W G hg) (Kernel (t B W G hg)) := by
  funext a b; apply propext; constructor
  · intro h; cases h with | gen x y n v e hn hv =>
      exact .gen (some x) (some y) n v ((family_iff B W G hg hk n).mp ⟨e,hn⟩) ((family_iff B W G hg hk v).mp ⟨e,hv⟩) ((fiber_plus B G hn).trans (fiber_plus B G hv).symm)
  · intro h; cases h with | gen l r n v hn hv eq =>
      obtain ⟨e,hne⟩ := (family_iff B W G hg hk n).mpr hn
      obtain ⟨f,hvf⟩ := (family_iff B W G hg hk v).mpr hv
      change plus B n = plus B v at eq
      rw [fiber_plus B G hne,fiber_plus B G hvf] at eq; subst f
      change Special G (ctx m l r n) (ctx m l r v)
      rw [pad B G hne,pad B G hvf]; exact .gen _ _ n v e hne hvf

def hat := goodClosure (m:=m) (Chain (Special G))
include hk in
theorem hat_eq : ∀ x y, (hat G).r x y ↔ (k (t B W G hg)).r x y := by
  unfold hat; rw [special_eq B W G hg hk]
  exact closure_is_k B W _ (traceStep_spec B W G hg).1
include B W hg hk in
theorem hat_Q (pg : AllP G) (j : Nat) : Good (hat G) ∧ Qn G (hat G) j := by
  let T := t B W G hg
  have ht : Good T := (traceStep_spec B W G hg).1
  have eq := hat_eq B W G hg hk
  refine ⟨(goodClosure_spec (m:=m) _).1,?_⟩
  intro x y h xy
  have low := (kernelStep_spec B T ht).2.2 T ht (fun _ => Iff.rfl)
  exact (eq _ _).mpr ((step_transfer B W G hg pg j).1 x y (low ((eq _ _).mp h)) xy)
include B W hg hk in
theorem hat_properties : Sep (C:=hat G) ∧ ∀ a, Kernel (hat G) a ↔ family G a := by
  let D := baseData B W G hg
  have rp (e a : S) (he : e ⋆ e = e) : D.pl (e ⋆ a) = e ⋆ D.pl a := by
    have r := B.cc (B.right a).choose_spec.2 e
    have ip : D.pl a ⋆ D.pl a = D.pl a := D.ipl a
    have id : e ⋆ D.pl a ⋆ (e ⋆ D.pl a) = e ⋆ D.pl a := by rw [← B.assoc,B.assoc e _ e,B.comm ip he,← B.assoc,he,B.assoc,ip]
    have z := ((B.right (e ⋆ a)).choose_spec.2 _ id).mp ((r _ id).mpr id)
    have w := (r _ (D.ipl (e ⋆ a))).mp (D.unitL _)
    rw [B.comm id (B.right (e ⋆ a)).choose_spec.1] at z
    exact z.symm.trans w
  have eq := hat_eq B W G hg hk
  constructor
  · intro e f he hf h
    exact integrated_K (baseLaws B W G hg) rp G (fun a => (B.left a).choose_spec.2) (fun _ _ z => z) hk he hf ((eq _ _).mp h)
  · intro a
    have ker := (kernelStep_spec B _ (traceStep_spec B W G hg).1).2.1 a
    refine Iff.trans ?_ (ker.trans (family_iff B W G hg hk a).symm)
    exact ⟨fun ⟨e,i,h⟩ => ⟨e,i,(eq _ _).mp h⟩,fun ⟨e,i,h⟩ => ⟨e,i,(eq _ _).mpr h⟩⟩
end ThesisAudit.KernelMeet.KFamily
