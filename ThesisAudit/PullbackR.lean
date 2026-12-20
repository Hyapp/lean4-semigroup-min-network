import ThesisAudit.DownGood
namespace ThesisAudit.KernelMeet
open TraceFormula PowerRepair
variable {S : Type u} {m : S → S → S} (T G : Cg m) (sub : ∀ {x y}, T.r x y → G.r x y)
def pull (B : Cg (prod T)) : Cg m where
  r x y := B.r (KernelMeet.q T x) (KernelMeet.q T y)
  iseqv := ⟨fun _ => B.iseqv.refl _, B.iseqv.symm, B.iseqv.trans⟩
  comp := fun h k => B.comp h k
private theorem qa (x : S) (s : Option S) : act (prod T) (KernelMeet.q T x) (s.map (KernelMeet.q T)) = KernelMeet.q T (act m x s) := by cases s <;> rfl
private theorem qp' (x : S) (j : Nat) : p (prod T) (KernelMeet.q T x) j = KernelMeet.q T (p m x j) := by induction j with | zero => rfl | succ j ih => simp only [p,ih]; rfl

theorem pull_good {B : Cg (prod T)} (ht : Good T) (hb : Good B) : Good (pull T B) := by
  apply (tests_iff _).mp; constructor
  · intro a b h s t; have hh := ((tests_iff B).mpr hb).1 (ht.1 h) (s.map (KernelMeet.q T)) (t.map (KernelMeet.q T)); simp only [qa] at hh; exact hh
  · intro a b h e hi; exact ((tests_iff B).mpr hb).2 (ht.2 h) (KernelMeet.q T e) hi

theorem pull_Qn {B : Cg (prod T)} {j} (hb : Qn (down T G sub) B j) : Qn G (pull T B) j := by
  intro x y hxy hg; have hh := hb (KernelMeet.q T x) (KernelMeet.q T y); rw [qp',qp'] at hh; exact hh hxy hg

def Sep {C : Cg m} := ∀ {e f}, m e e = e → m f f = f → C.r e f → e = f

theorem pull_trace {B : Cg (prod T)} (sep : Sep (C:=B)) {e f : S} (he : m e e = e) (hf : m f f = f) : (pull T B).r e f ↔ T.r e f := by
  constructor
  · intro h; exact Quotient.exact (sep (congrArg (KernelMeet.q T) he) (congrArg (KernelMeet.q T) hf) h)
  · intro h; have hh : KernelMeet.q T e = KernelMeet.q T f := Quotient.sound h; change B.r (KernelMeet.q T e) (KernelMeet.q T f); rw [hh]; exact B.iseqv.refl _

-- Requires only the structural data on the quotient; the Q and separation
-- properties of the comparison congruence are proved, not additional premises.
private theorem comparison {D : Data S} (H : Laws D) (C : Cg D.m) (hc : Good C) (hp : AllP C) (hk : KLaw C)
    (ls : ∀ a, Lstar D.m a (D.st a)) (rs : ∀ a, Rtilde D.m a (D.pl a))
    (rp : ∀ e x, D.m e e = e → D.pl (D.m e x) = D.m e (D.pl x))
    (tr : ∀ {e f}, D.m e e = e → D.m f f = f → (D.pi e f ↔ C.r e f)) : ∃ B : Cg D.m, Good B ∧ (∀ j, Qn C B j) ∧ Sep (C:=B) := by
  have h := integrated_Qn H C hc hp ls rs rp tr
  exact ⟨k (traceCg H),(h 0).1,fun j => (h j).2.1,fun he hf hrel => integrated_K H rp C ls (fun i k z => (tr i k).mp z) hk he hf hrel⟩

theorem pull_witness (ht : Good T) (hd : Good (down T G sub) ∧ AllP (down T G sub) ∧ KLaw (down T G sub))
    (D : Data (Q T)) (hm : D.m = prod T) (H : Laws D)
    (ls : ∀ a, Lstar D.m a (D.st a)) (rs : ∀ a, Rtilde D.m a (D.pl a))
    (rp : ∀ e x, D.m e e = e → D.pl (D.m e x) = D.m e (D.pl x))
    (tr : ∀ {e f}, D.m e e = e → D.m f f = f → (D.pi e f ↔ (down T G sub).r e f)) :
    ∃ C : Cg m, Good C ∧ (∀ j, Qn G C j) ∧ ∀ {e f}, m e e = e → m f f = f → (C.r e f ↔ T.r e f) := by
  let C : Cg D.m := hm.symm ▸ down T G sub
  have aux {op : Q T → Q T → Q T} (h : op = prod T) :
      let c : Cg op := h.symm ▸ down T G sub
      Good c ∧ AllP c ∧ KLaw c ∧ ∀ e f, c.r e f ↔ (down T G sub).r e f := by subst op; exact ⟨hd.1,hd.2.1,hd.2.2,fun _ _ => Iff.rfl⟩
  have hc := aux hm
  obtain ⟨B,hb,hq,hs⟩ := comparison H C hc.1 hc.2.1 hc.2.2.1 ls rs rp (fun he hf => (tr he hf).trans (hc.2.2.2 _ _).symm)
  have move {op : Q T → Q T → Q T} (h : op = prod T) (b : Cg op) (g : Good b) (p : ∀ j, Qn (h.symm ▸ down T G sub) b j) (s : Sep (C:=b)) : ∃ b' : Cg (prod T), Good b' ∧ (∀ j, Qn (down T G sub) b' j) ∧ Sep (C:=b') := by subst op; exact ⟨b,g,p,s⟩
  obtain ⟨b,g,v,s⟩ := move hm B hb hq hs
  exact ⟨pull T b,pull_good T ht g,fun j => pull_Qn T G sub (v j),fun he hf => pull_trace T s he hf⟩
-- Final order argument: C, not gamma3, is the Q-witness of trace theta.
def Incl (A B : Cg m) := ∀ ⦃x y⦄, A.r x y → B.r x y
def TrEq (A B : Cg m) := ∀ ⦃e f⦄, m e e = e → m f f = f → (A.r e f ↔ B.r e f)
theorem close_R {theta g2 g3 C : Cg m} (good3 : Good g3) (goodT : Good theta)
    (r3 : ∀ j, Rn g3 G j)
    (leastT : ∀ B : Cg m, Good B → (∀ j, Rn B G j) → Incl theta B)
    (minQ : ∀ B : Cg m, Good B → Qn G B 0 → Incl g2 B)
    (goodC : Good C) (qc : Qn G C 0) (tc : TrEq C theta)
    (t32 : TrEq g3 g2) (minTrace : ∀ B : Cg m, Good B → TrEq B g2 → Incl g3 B) :
    Incl theta g3 ∧ Incl g3 theta := by
  have lo := leastT g3 good3 r3
  have hi := minQ C goodC qc
  have tt : TrEq theta g2 := fun {_ _} he hf => ⟨fun h => (t32 he hf).mp (lo h),fun h => (tc he hf).mp (hi h)⟩
  exact ⟨lo,minTrace theta goodT tt⟩
end ThesisAudit.KernelMeet
