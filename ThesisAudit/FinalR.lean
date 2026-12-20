import ThesisAudit.GammaThree
namespace ThesisAudit.KernelMeet
open TraceFormula
variable {S : Type u} {D : Data S} (H : Laws D)
include H in
private theorem pcg (C : Cg D.m) (hc : Good C) (rs : ∀ a, Rtilde D.m a (D.pl a)) {a b} (h : C.r a b) : C.r (D.pl a) (D.pl b) := by
  have fix {x y} (hxy : C.r x y) : C.r (D.m (D.pl y) (D.pl x)) (D.pl x) := by
    have hh := C.comp (C.iseqv.refl (D.pl y)) hxy; rw [D.unitL] at hh
    exact (((tests_iff C).mpr hc).2 (rs x) (D.pl y) (by rw [D.ipl]; exact C.iseqv.refl _)).mp (C.iseqv.trans hh (C.iseqv.symm hxy))
  have hh := fix (C.iseqv.symm h); rw [H.comm (D.ipl a) (D.ipl b)] at hh
  exact C.iseqv.trans (C.iseqv.symm (fix h)) hh
private theorem onto {m : S → S → S} (T : Cg m) (x : Q T) : ∃ a, x = KernelMeet.q T a := Quotient.inductionOn x (fun a => ⟨a,rfl⟩)
include H in
theorem quotient_comparison (T G : Cg D.m) (sub : ∀ {a b}, T.r a b → G.r a b) (ht : Good T) (hg : Good G) (pg : AllP G) (hr : ∀ j, Rn T G j)
    (ls : ∀ a, Lstar D.m a (D.st a)) (rs : ∀ a, Rtilde D.m a (D.pl a))
    (rp : ∀ e x, D.m e e = e → D.pl (D.m e x) = D.m e (D.pl x)) :
    ∃ C : Cg D.m, Good C ∧ (∀ j, Qn G C j) ∧ TrEq C T := by
  let A : Support D.m := ⟨D.st,D.ist,D.unitR,ls,@H.comm⟩
  have wa : ∀ e x, D.m e e = e → D.m e x = D.m x (A.st (D.m e x)) := fun e x he => (D.moveL x e he).symm
  let δ := down T G sub
  let q := KernelMeet.q T
  let st : Q T → Q T := Quotient.lift (fun a => q (D.st a)) (fun _ _ h => Quotient.sound (star_compat T A ht h))
  let pl : Q T → Q T := Quotient.lift (fun a => q (D.pl a)) (fun _ _ h => Quotient.sound (pcg H T ht rs h))
  have idemRep (e : Q T) (he : prod T e e = e) : ∃ f, D.m f f = f ∧ e = q f := by
    obtain ⟨a,rfl⟩ := onto T e
    exact ⟨_,D.ist a,Quotient.sound (idempotent_lift T A wa ht (Quotient.exact he))⟩
  let d : Data (Q T) := {
    m := prod T, st := st, pl := pl, pi := δ.r
    ist := by intro x; obtain ⟨a,rfl⟩ := onto T x; exact congrArg q (D.ist a)
    ipl := by intro x; obtain ⟨a,rfl⟩ := onto T x; exact congrArg q (D.ipl a)
    unitR := by intro x; obtain ⟨a,rfl⟩ := onto T x; exact congrArg q (D.unitR a)
    unitL := by intro x; obtain ⟨a,rfl⟩ := onto T x; exact congrArg q (D.unitL a)
    moveR := by intro x e he; obtain ⟨a,rfl⟩ := onto T x; obtain ⟨f,hf,rfl⟩ := idemRep e he; exact congrArg q (D.moveR a f hf)
    moveL := by intro x e he; obtain ⟨a,rfl⟩ := onto T x; obtain ⟨f,hf,rfl⟩ := idemRep e he; exact congrArg q (D.moveL a f hf)
    symm := δ.iseqv.symm, trans := δ.iseqv.trans
    normalR := by intro x e f _ _ h; obtain ⟨a,rfl⟩ := onto T x; obtain ⟨b,rfl⟩ := onto T e; obtain ⟨c,rfl⟩ := onto T f; exact pcg H G hg rs (G.comp (G.iseqv.refl a) h)
    normalL := by intro x e f _ _ h; obtain ⟨a,rfl⟩ := onto T x; obtain ⟨b,rfl⟩ := onto T e; obtain ⟨c,rfl⟩ := onto T f; exact star_compat G A hg (G.comp h (G.iseqv.refl a)) }
  have laws : Laws d := {
    assoc := by intro x y z; obtain ⟨a,rfl⟩ := onto T x; obtain ⟨b,rfl⟩ := onto T y; obtain ⟨c,rfl⟩ := onto T z; exact congrArg q (H.assoc a b c)
    comm := by intro x y hx hy; obtain ⟨a,ha,rfl⟩ := idemRep x hx; obtain ⟨b,hb,rfl⟩ := idemRep y hy; exact congrArg q (H.comm ha hb)
    refl := fun _ => δ.iseqv.refl _
    meet := fun h k => δ.comp h k
    fix := by intro x hx; obtain ⟨a,ha,rfl⟩ := idemRep x hx; exact congrArg q (H.fix ha)
    prodS := by intro x y; obtain ⟨a,rfl⟩ := onto T x; obtain ⟨b,rfl⟩ := onto T y; exact congrArg q (H.prodS a b)
    prodP := by intro x y; obtain ⟨a,rfl⟩ := onto T x; obtain ⟨b,rfl⟩ := onto T y; exact congrArg q (H.prodP a b)
    restrictS := by intro x e he; obtain ⟨a,rfl⟩ := onto T x; obtain ⟨f,hf,rfl⟩ := idemRep e he; exact congrArg q (H.restrictS a hf) }
  apply pull_witness T G sub ht (quotient_KP T G sub A D.pl D.ipl D.unitL rs wa ht hg pg hr) d rfl laws
  · intro x; obtain ⟨a,rfl⟩ := onto T x; exact ht.1 (ls a)
  · intro x; obtain ⟨a,rfl⟩ := onto T x; exact ht.2 (rs a)
  · intro e x he; obtain ⟨f,hf,rfl⟩ := idemRep e he; obtain ⟨a,rfl⟩ := onto T x; exact congrArg q (rp f a hf)
  · intros; exact Iff.rfl

theorem gamma3_min_R (G : Cg D.m) (hg : Good G) (pg : AllP G)
    (ls : ∀ a, Lstar D.m a (D.st a)) (rs : ∀ a, Rtilde D.m a (D.pl a))
    (rp : ∀ e x, D.m e e = e → D.pl (D.m e x) = D.m e (D.pl x))
    (tr : ∀ {e f}, D.m e e = e → D.m f f = f → (D.pi e f ↔ G.r e f)) :
    let C := k (traceCg H)
    Good (rMeet G) ∧ (∀ j, Rn (rMeet G) G j) ∧ TrEq (rMeet G) C ∧
    (∀ V : Cg D.m, TrEq V C → Incl (rMeet G) V) ∧
    ∀ V : Cg D.m, Good V → (∀ j, Rn V G j) → Incl (rMeet G) V := by
  obtain ⟨b,gb,tb,mb,rb⟩ := gamma3_verified H G hg pg ls rs rp tr
  obtain ⟨gt,rt,mt⟩ := rMeet_spec G
  have qc := integrated_Qn H G hg pg ls rs rp tr 0
  let T := traceCg H
  have gT : Good T := ⟨fun h => sigma_good_L H h,fun h => sigma_good_R H rp h⟩
  let A : Support D.m := ⟨D.st,D.ist,D.unitR,ls,@H.comm⟩
  have kt : Incl (k T) T := fun {_ _} h => (minimum T A gT).2.2 T gT (fun _ => Iff.rfl) h
  have tg : Incl T G := fun {_ _} h => lower_bound D G.r G.iseqv G.comp (fun he hf z => (tr he hf).mp z) h
  have bg := mb (k T) (fun {_ _} _ _ => Iff.rfl)
  have sub : Incl (rMeet G) G := fun {_ _} h => tg (kt (bg (mt b gb rb h)))
  obtain ⟨v,gv,qv,tv⟩ := quotient_comparison H _ G (fun h => sub h) gt hg pg rt ls rs rp
  obtain ⟨lo,hi⟩ := close_R G gb gt rb mt (fun V g q => fun {_ _} h => qc.2.2 V g q h) gv (qv 0) tv tb (fun V _ h => mb V h)
  exact ⟨gt,rt,(fun {_ _} he hf => ⟨fun h => (tb he hf).mp (lo h),fun h => hi ((tb he hf).mpr h)⟩), (fun V h => fun {_ _} z => mb V h (lo z)),mt⟩
end ThesisAudit.KernelMeet
