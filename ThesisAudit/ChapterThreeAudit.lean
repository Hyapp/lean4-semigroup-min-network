import ThesisAudit.NineAxioms
import ThesisAudit.Separation
namespace ThesisAudit.ChapterThree
open KernelMeet TraceFormula
variable {S : Type u} {m : S → S → S} (B : GreenBase m) (W : KernelMeet.TypeA B) (C : Cg m)
include W in
theorem quotient_closed (hc : Good C) : ∃ U : GreenBase (prod C), KernelMeet.TypeA U ∧
    (∀ a, star U (KernelMeet.q C a) = KernelMeet.q C (star B a)) ∧ (∀ a, plus U (KernelMeet.q C a) = KernelMeet.q C (plus B a)) := by
  let q := KernelMeet.q C
  have P := Nine.fromGreen B W
  let A : Support m := ⟨star B,fun a => (P.viii a).1,fun a => (P.iii a).1,fun a => (B.left a).choose_spec.2,@B.comm⟩
  let D : Connection.Base S := ⟨m,star B,plus B,B.assoc,@B.comm,A.idem,fun a => (P.viii a).2,A.green,fun a => (B.right a).choose_spec.2⟩
  let s : Q C → Q C := Quotient.lift (fun x => q (star B x)) (fun _ _ h => Quotient.sound (star_compat C A hc h))
  let p : Q C → Q C := Quotient.lift (fun x => q (plus B x)) (fun _ _ h => Quotient.sound (Separation.supports D C hc h).2)
  have rep (x : Q C) : ∃ a, x = q a := Quotient.inductionOn x (fun a => ⟨a,rfl⟩)
  have lift (x : Q C) (h : prod C x x = x) : ∃ a, m a a = a ∧ x = q a := by
    obtain ⟨a,rfl⟩ := rep x
    exact ⟨_,A.idem a,Quotient.sound (idempotent_lift C A (fun e y he => (W.moveL y e he).symm) hc (Quotient.exact h))⟩
  have U : Nine.Printed (prod C) s p := {
    assoc := by intro x y z; obtain ⟨a,rfl⟩ := rep x; obtain ⟨b,rfl⟩ := rep y; obtain ⟨c,rfl⟩ := rep z; exact congrArg q (P.assoc a b c)
    comm := by intro x y hx hy; obtain ⟨a,ha,rfl⟩ := lift x hx; obtain ⟨b,hb,rfl⟩ := lift y hy; exact congrArg q (P.comm ha hb)
    i := by intro x hx; obtain ⟨a,ha,rfl⟩ := lift x hx; exact congrArg q (P.i a ha)
    ii := by intro x; obtain ⟨a,rfl⟩ := rep x; exact ⟨congrArg q (P.ii a).1,congrArg q (P.ii a).2⟩
    iii := by intro x; obtain ⟨a,rfl⟩ := rep x; exact ⟨congrArg q (P.iii a).1,congrArg q (P.iii a).2⟩
    iv := by intro x y; obtain ⟨a,rfl⟩ := rep x; obtain ⟨b,rfl⟩ := rep y; exact ⟨congrArg q (P.iv a b).1,congrArg q (P.iv a b).2⟩
    v := by intro x y; obtain ⟨a,rfl⟩ := rep x; obtain ⟨b,rfl⟩ := rep y; exact ⟨congrArg q (P.v a b).1,congrArg q (P.v a b).2⟩
    vi := by intro x y; obtain ⟨a,rfl⟩ := rep x; obtain ⟨b,rfl⟩ := rep y; exact ⟨congrArg q (P.vi a b).1,congrArg q (P.vi a b).2⟩
    vii := by intro x y; obtain ⟨a,rfl⟩ := rep x; obtain ⟨b,rfl⟩ := rep y; exact ⟨congrArg q (P.vii a b).1,congrArg q (P.vii a b).2⟩
    viii := by intro x; obtain ⟨a,rfl⟩ := rep x; exact ⟨congrArg q (P.viii a).1,congrArg q (P.viii a).2⟩
    ix := by intro x; obtain ⟨a,rfl⟩ := rep x; exact ⟨fun u v => (hc.1 (A.green a) u v).mp,fun e he => (hc.2 (D.rs a) e he).mp⟩ }
  obtain ⟨V,hv,hs,hp⟩ := Nine.toGreen U
  exact ⟨V,hv,fun a => congrFun hs (q a),fun a => congrFun hp (q a)⟩
include W in
theorem quotient_cc (hc : Good C) {x y : Q C} (h : Rtilde (prod C) x y) (z : Q C) : Rtilde (prod C) (prod C z x) (prod C z y) := by
  obtain ⟨U,_⟩ := quotient_closed B W C hc; exact U.cc h z
open Connection
variable (D : Connection.Base S) (pr : ∀ e a, D.m e e = e → D.pl (D.m e a) = D.m e (D.pl a)) (w : Connection.TypeA D)
include pr w in
theorem round_trip (a : S) : (∀ x, Below D (D.pl a) x → Below D (beta D a (alpha D a x)) x) ∧ (∀ y, Below D (D.st a) y → Below D (alpha D a (beta D a y)) y) := by
  have h := A_to_inverse D pr w a
  exact ⟨fun x hx => ⟨hx.1,by rw [h.1 x hx]; exact hx.1⟩,fun y hy => ⟨hy.1,by rw [h.2 y hy]; exact hy.1⟩⟩
include pr w in
theorem alpha_connects (a : S) : Connects D a (alpha D a) := by
  obtain ⟨f,c⟩ := (ic_iff D pr).mp w a
  constructor
  · intro x hx; rw [← unique_map D c hx]; exact c.1 x hx
  constructor
  · intro y hy; obtain ⟨x,hx,eq⟩ := c.2.1 y hy; exact ⟨x,hx,(unique_map D c hx).symm.trans eq⟩
  · exact ((A_iff_injective D pr).mp w a).1
end ThesisAudit.ChapterThree
