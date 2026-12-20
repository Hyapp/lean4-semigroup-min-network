import ThesisAudit.QIntegrated
namespace ThesisAudit.KernelMeet
open TraceFormula PowerRepair
variable {S : Type u} {D : Data S}
def Central (D : Data S) (a : S) := ∀ e, D.m e e = e → D.m e a = D.m a e
def StrongK (G : Cg D.m) := ∀ x y j, D.m x (p D.m y (j+1)) = D.m x (p D.m y j) → G.r x y → Central D y
variable (H : Laws D) (G : Cg D.m)
local infixl:70 " ⋆ " => D.m
-- Only the first positive exponent of K is needed for this implication.
theorem kernel_central (tr : ∀ {e f}, e ⋆ e = e → f ⋆ f = f → D.pi e f → G.r e f)
    (hk : StrongK (D:=D) G) {a} (h : Kernel (traceCg H) a) : Central D a := by
  obtain ⟨x,hx,ha⟩ := trace_absorber H G _ (fun _ _ => Iff.rfl) tr a h
  apply hk x a 0 _ hx
  change x ⋆ (a ⋆ a) = x ⋆ a; rw [← H.assoc,ha]; exact ha
-- The two tests occurring in the chapter-3 description of mu, including the
-- adjoined identity (first two components). No inverse in an image is assumed.
def SameAction (D : Data S) (a b : S) := D.st a = D.st b ∧ D.pl a = D.pl b ∧
    ∀ e, D.m e e = e → D.st (D.m e a) = D.st (D.m e b) ∧ D.pl (D.m a e) = D.pl (D.m b e)
include H in
theorem central_action (rp : ∀ e a, e ⋆ e = e → D.pl (e ⋆ a) = e ⋆ D.pl a)
    {a} (h : Central D a) : SameAction D a (D.st a) := by
  have starUnit : a ⋆ D.pl a = a := (h _ (D.ipl a)).symm.trans (D.unitL a)
  have plusUnit : D.st a ⋆ a = a := (h _ (D.ist a)).trans (D.unitR a)
  have hs := H.restrictS a (D.ipl a); rw [starUnit] at hs
  have hp := rp _ a (D.ist a); rw [plusUnit] at hp
  have eq := hp.trans hs.symm
  have fixP : D.pl (D.st a) = D.st a := by

    -- use pl(st a)*st a=st a together with restriction of pl on e*e
    have z := rp (D.st a) (D.st a) (D.ist a)
    rw [D.ist,H.comm (D.ist a) (D.ipl _),D.unitL] at z
    exact z
  refine ⟨(H.fix (D.ist a)).symm,eq.trans fixP.symm,?_⟩
  intro e he
  have hi : (D.st a ⋆ e) ⋆ (D.st a ⋆ e) = D.st a ⋆ e := by
    rw [← H.assoc,H.assoc (D.st a) e (D.st a),H.comm he (D.ist a),← H.assoc,D.ist,H.assoc,he]
  constructor
  · rw [h e he,H.restrictS a he,H.comm he (D.ist a),H.fix hi]
  · rw [← h e he,rp e a he,eq,H.comm (D.ist a) he,rp e (D.st a) he,fixP]

theorem k_separates (ls : ∀ a, Lstar D.m a (D.st a))
    (rp : ∀ e a, e ⋆ e = e → D.pl (e ⋆ a) = e ⋆ D.pl a)
    (tr : ∀ {e f}, e ⋆ e = e → f ⋆ f = f → D.pi e f → G.r e f)
    (hk : StrongK (D:=D) G) (M : Cg D.m) (gm : Good M)
    (charM : ∀ a b, M.r a b ↔ SameAction D a b)
    {e f} (he : e ⋆ e = e) (hf : f ⋆ f = f) (hef : (k (traceCg H)).r e f) : e = f := by
  let T := traceCg H
  let A : Support D.m := ⟨D.st,D.ist,D.unitR,ls,@H.comm⟩
  have gt : Good T := ⟨fun h => sigma_good_L H h,fun h => sigma_good_R H rp h⟩
  let F : Bool → Cg D.m := fun i => if i then M else T
  have goodMeet : Good (meet F) := meet_good F (fun i => by cases i <;> first | exact gt | exact gm)
  have ker (a : S) : Kernel (meet F) a ↔ Kernel T a := by
    constructor
    · rintro ⟨z,hz,h⟩; exact ⟨z,hz,h false⟩
    · intro h; refine ⟨D.st a,D.ist a,?_⟩; intro i; cases i with
      | false => exact (canonical T A gt a).mp h
      | true => exact (charM _ _).mpr (central_action H rp (kernel_central H G tr hk h))
  have hm := (minimum T A gt).2.2 _ goodMeet ker hef true
  have hh := ((charM _ _).mp hm).1
  simpa only [H.fix he,H.fix hf] using hh
end ThesisAudit.KernelMeet
