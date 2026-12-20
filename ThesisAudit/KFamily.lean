import ThesisAudit.TraceKernelAudit
import ThesisAudit.CentralPowers
namespace ThesisAudit.KernelMeet.KFamily
open TraceFormula
variable {S : Type u} {m : S → S → S} (B : GreenBase m) (W : TypeA B) (G : Cg m) (hg : Good G) (hk : KLaw G)
local infixl:70 " ⋆ " => m
def fiber (e a : S) := m e e = e ∧ MixedH (m:=m) a e ∧ ∃ f, m f f = f ∧ m f a = f ∧ G.r f e
def family (a : S) := ∃ e, fiber G e a
include B in
theorem fiber_plus {a e} (h : fiber G e a) : plus B a = e := by
  have rs : Rtilde m a (plus B a) := (B.right a).choose_spec.2
  have hp : plus B a ⋆ plus B a = plus B a := (B.right a).choose_spec.1
  have one := (rs _ h.1).mp ((h.2.1.2 _ h.1).mpr h.1)
  have two := (h.2.1.2 _ hp).mp ((rs _ hp).mpr hp)
  rw [B.comm h.1 hp] at one; exact one.symm.trans two
include W hg hk in
theorem family_iff (a : S) : family G a ↔ Kernel (traceStep B W G hg) a := by
  have left := (chapter4_three B W G hg a).2
  constructor
  · rintro ⟨e,h⟩; obtain ⟨f,hf,fa,fe⟩ := h.2.2
    apply left.mpr; exact ⟨f,hf,by rw [fiber_plus B G h]; exact fe,fa⟩
  · intro ha
    have cent := kernel_central (baseLaws B W G hg) G (fun _ _ h => h) hk ha
    have hs := CentralPowers.supports (star B) (plus B) (fun x => (B.left x).choose_spec.1) (fun x => (B.right x).choose_spec.1) (fun x => (B.left x).choose_spec.2) (fun x => (B.right x).choose_spec.2) cent
    obtain ⟨f,hf,hp,fa⟩ := left.mp ha
    refine ⟨star B a,(B.left a).choose_spec.1,hs.2,f,hf,fa,?_⟩
    rwa [hs.1]
include B W hg hk in
theorem family_normal : NormalSub (m:=m) (star B) (plus B) (family G) := by
  have eq := funext (fun a => propext (family_iff B W G hg hk a))
  rw [eq]; exact kernel_normal B W _ (traceStep_spec B W G hg).1
include B W hg hk in
theorem family_central {a} (h : family G a) : ∀ e, e ⋆ e = e → e ⋆ a = a ⋆ e :=
  kernel_central (baseLaws B W G hg) G (fun _ _ h => h) hk ((family_iff B W G hg hk a).mp h)
include B W hg hk in
theorem replace_same {e n v} (hn : fiber G e n) (hv : fiber G e v) (x y : S) : family G (x ⋆ n ⋆ y) ↔ family G (x ⋆ v ⋆ y) := by
  have F := family_normal B W G hg hk
  have both {a b} (ha : fiber G e a) (hb : fiber G e b) (h : family G (x ⋆ a ⋆ y)) : family G (x ⋆ b ⋆ y) := by
    have z := (F.remove x y a ⟨e,ha⟩ h).2
    rw [fiber_plus B G ha] at z
    have k := F.insert (x ⋆ e) y b ⟨e,hb⟩ z
    have eb := (hb.2.1.2 e hb.1).mpr hb.1
    rwa [B.assoc x e b,eb] at k
  exact ⟨both hn hv,both hv hn⟩
include B W hg hk in
theorem context_H {e a} (ha : fiber G e a) (x y : S) : MixedH (m:=m) (x ⋆ a ⋆ y) (x ⋆ e ⋆ y) := by
  have ac := family_central B W G hg hk (a:=a) ⟨e,ha⟩
  have al := ha.2.1.1
  have ar := ha.2.1.2
  have sl (v : S) := (B.left v).choose_spec.2
  have sr (v : S) := (B.right v).choose_spec.2
  constructor
  · intro s t
    have law (u : S) (v : Option S) : act m (x ⋆ u ⋆ y) v = x ⋆ (u ⋆ act m y v) := by
      cases v with | none => exact B.assoc x u y | some z => exact (B.assoc _ _ _).trans (B.assoc _ _ _)
    simp only [law]

    have step (u v : S) (h : ∀ f, f ⋆ f = f → f ⋆ u = u ⋆ f) :
        (B.left x).choose ⋆ (u ⋆ v) = u ⋆ ((B.left x).choose ⋆ v) := by rw [← B.assoc,h _ (B.left x).choose_spec.1,B.assoc]
    refine ((sl x) (some (a ⋆ act m y s)) (some (a ⋆ act m y t))).trans ?_
    change (B.left x).choose ⋆ (a ⋆ act m y s) = (B.left x).choose ⋆ (a ⋆ act m y t) ↔ _
    refine Iff.trans ?_ ((sl x) (some (e ⋆ act m y s)) (some (e ⋆ act m y t))).symm
    simp only [act,step a _ ac,step e _ (fun _ hf => B.comm hf ha.1)]
    exact al (some _) (some _)
  · have aux (u : S) (hu : ∀ f, f ⋆ f = f → f ⋆ u = u ⋆ f) : Rtilde m (x ⋆ u ⋆ y) (x ⋆ (B.right y).choose ⋆ u) := by
      have z := B.cc (sr y) (x ⋆ u)
      rw [B.assoc x u (B.right y).choose,← hu _ (B.right y).choose_spec.1,← B.assoc] at z
      exact z
    intro f hf
    exact (aux a ac f hf).trans ((B.cc ar (x ⋆ (B.right y).choose) f hf).trans (aux e (fun _ hh => B.comm hh ha.1) f hf).symm)
end ThesisAudit.KernelMeet.KFamily
