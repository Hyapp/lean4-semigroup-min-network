import ThesisAudit.QuotientK
namespace ThesisAudit.KernelMeet
open TraceFormula
variable {S : Type u} {m : S → S → S} (T G : Cg m) (sub : ∀ {a b}, T.r a b → G.r a b)
private theorem rep1 (v : Option (Q T)) : ∃ s : Option S, v = s.map (KernelMeet.q T) := by
  cases v with | none => exact ⟨none,rfl⟩ | some v => induction v using Quotient.inductionOn with | _ s => exact ⟨some s,rfl⟩
private theorem act1 (s : Option S) (x : S) : act (prod T) (KernelMeet.q T x) (s.map (KernelMeet.q T)) = KernelMeet.q T (act m x s) := by cases s <;> rfl
private theorem act_cong {a b} (h : G.r a b) (s : Option S) : G.r (act m a s) (act m b s) := by cases s with | none => exact h | some x => exact G.comp h (G.iseqv.refl x)
private theorem pairs {a b c d} (h : G.r a b) (k : G.r c d) : G.r a c ↔ G.r b d :=
  ⟨fun z => G.iseqv.trans (G.iseqv.symm h) (G.iseqv.trans z k), fun z => G.iseqv.trans h (G.iseqv.trans z (G.iseqv.symm k))⟩
variable (A : Support m) (pl : S → S) (ip : ∀ a, m (pl a) (pl a) = pl a) (unit : ∀ a, m (pl a) a = a) (rg : ∀ a, Rtilde m a (pl a))
include A in
private theorem stEq (ht : Good T) {a b} (h : Lstar (prod T) (KernelMeet.q T a) (KernelMeet.q T b)) : T.r (A.st a) (A.st b) := by
  have fix {x y} (hxy : Lstar (prod T) (KernelMeet.q T x) (KernelMeet.q T y)) : T.r (m (A.st y) (A.st x)) (A.st y) := by
    have hz := (hxy (some (KernelMeet.q T (A.st x))) none).mp (congrArg (KernelMeet.q T) (A.unit x))
    exact (((tests_iff T).mpr ht).1 (A.green y) (some (A.st x)) none).mp (Quotient.exact hz)
  have h1 := fix h; have h2 := fix (fun s t => (h s t).symm); rw [A.comm (A.idem b) (A.idem a)] at h1
  exact T.iseqv.trans (T.iseqv.symm h2) h1
include A ip unit rg in
private theorem plEq (ht : Good T) {a b} (h : Rtilde (prod T) (KernelMeet.q T a) (KernelMeet.q T b)) : T.r (pl a) (pl b) := by
  have fix {x y} (hxy : Rtilde (prod T) (KernelMeet.q T x) (KernelMeet.q T y)) : T.r (m (pl x) (pl y)) (pl y) := by
    have hz := (hxy (KernelMeet.q T (pl x)) (congrArg (KernelMeet.q T) (ip x))).mp (congrArg (KernelMeet.q T) (unit x))
    exact (((tests_iff T).mpr ht).2 (rg y) (pl x) (by rw [ip]; exact T.iseqv.refl _)).mp (Quotient.exact hz)
  have h1 := fix h; have h2 := fix (fun e he => (h e he).symm); rw [A.comm (ip b) (ip a)] at h2
  exact T.iseqv.trans (T.iseqv.symm h2) h1
include A ip unit rg in
theorem down_good (ht : Good T) (hg : Good G) : Good (down T G sub) := by
  apply (tests_iff _).mp; constructor
  · intro a b; induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
        intro h v w; obtain ⟨s,rfl⟩ := rep1 T v; obtain ⟨t,rfl⟩ := rep1 T w
        change (down T G sub).r (act (prod T) (KernelMeet.q T a) _) (act (prod T) (KernelMeet.q T a) _) ↔ (down T G sub).r (act (prod T) (KernelMeet.q T b) _) (act (prod T) (KernelMeet.q T b) _)
        simp only [act1]; have he := sub (stEq T A ht h)
        exact (((tests_iff G).mpr hg).1 (A.green a) s t).trans ((pairs G (act_cong G he s) (act_cong G he t)).trans (((tests_iff G).mpr hg).1 (A.green b) s t).symm)
  · intro a b; induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
        intro h e; induction e using Quotient.inductionOn with | _ e =>
          intro hE; have he := sub (plEq T A pl ip unit rg ht h)
          exact (((tests_iff G).mpr hg).2 (rg a) e hE).trans ((pairs G (G.comp (G.iseqv.refl e) he) he).trans (((tests_iff G).mpr hg).2 (rg b) e hE).symm)
include A ip unit rg in
theorem quotient_KP (wa : ∀ e x, m e e = e → m e x = m x (A.st (m e x))) (ht : Good T) (hg : Good G) (hp : AllP G) (hr : ∀ j, Rn T G j) :
    Good (down T G sub) ∧ AllP (down T G sub) ∧ KLaw (down T G sub) :=
  ⟨down_good T G sub A pl ip unit rg ht hg,down_P T G sub hp,down_K T G sub A wa ht hr⟩
end ThesisAudit.KernelMeet
