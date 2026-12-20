import ThesisAudit.NormalKernel
namespace ThesisAudit.KernelMeet.TauAudit
open TraceFormula
variable {S : Type u} {D : Data S} (H : Laws D) {N : S → Prop} (F : NormalSub (m:=D.m) D.st D.pl N)
local infixl:70 " ⋆ " => D.m
def ctx (m : S → S → S) (l r : Option S) (n : S) := act m (l.elim n (fun x => m x n)) r
inductive Tau (D : Data S) (N : S → Prop) : S → S → Prop where
  | gen (l r : Option S) (a b : S) : N a → N b → D.pl a = D.pl b → Tau D N (ctx D.m l r a) (ctx D.m l r b)
include H in
private theorem fixP {e} (he : e ⋆ e = e) (rs : ∀ x, Rtilde D.m x (D.pl x)) : D.pl e = e := by
  have h := (rs e e he).mp he; rw [H.comm he (D.ipl e),D.unitL] at h; exact h.symm
include H F in
private theorem replaceCtx (x y a b : S) (ha : N a) (hb : N b) (eq : D.pl a = D.pl b) (h : N (x ⋆ a ⋆ y)) : N (x ⋆ b ⋆ y) := by
  have z := (F.remove x y a ha h).2; rw [eq] at z
  have k := F.insert (x ⋆ D.pl b) y b hb z; rwa [H.assoc x _ b,D.unitL] at k
include H F in
theorem preserves {u v} (h : Tau D N u v) : N u → N v := by
  cases h with | gen l r a b ha hb eq =>
    intro h; cases l with
    | some x => cases r with
      | some y => exact replaceCtx H F x y a b ha hb eq h
      | none =>
        let e := D.st (x ⋆ b)
        have k := replaceCtx H F x e a b ha hb eq (F.closed h (F.full _ (D.ist _)))
        change N (x ⋆ b); simpa only [e,D.unitR] using k
    | none => cases r with
      | none => exact hb
      | some y =>
        let e := D.pl (b ⋆ y)
        have z := F.closed (F.full _ (D.ipl (b ⋆ y))) h
        change N (e ⋆ (a ⋆ y)) at z; rw [← H.assoc] at z
        have k := replaceCtx H F e y a b ha hb eq z
        rw [H.assoc] at k; change N (b ⋆ y); simpa only [e,D.unitL] using k

theorem symmTau {a b} (h : Tau D N a b) : Tau D N b a := by cases h with | gen l r a b ha hb eq => exact .gen l r b a hb ha eq.symm
include F in
theorem reflTau (a : S) : Tau D N a a := by
  have h := Tau.gen (D:=D) (N:=N) (some a) none (D.st a) (D.st a) (F.full _ (D.ist a)) (F.full _ (D.ist a)) rfl
  change Tau D N (a ⋆ D.st a) (a ⋆ D.st a) at h; rwa [D.unitR] at h
include H F in
theorem tauKernel (rs : ∀ x, Rtilde D.m x (D.pl x)) (a : S) : N a ↔ ∃ e, e ⋆ e = e ∧ Tau D N a e := by
  constructor
  · intro ha; exact ⟨D.pl a,D.ipl a,.gen none none a (D.pl a) ha (F.full _ (D.ipl a)) (fixP H (D.ipl a) rs).symm⟩
  · rintro ⟨e,he,h⟩; exact preserves H F (symmTau h) (F.full e he)

inductive Chain (R : S → S → Prop) : S → S → Prop where
  | one {a b} : R a b → Chain R a b
  | more {a b c} : Chain R a b → R b c → Chain R a c
include H F in
theorem chainKernel (rs : ∀ x, Rtilde D.m x (D.pl x)) (a : S) : N a ↔ ∃ e, e ⋆ e = e ∧ Chain (Tau D N) a e := by
  constructor
  · intro ha; obtain ⟨e,he,h⟩ := (tauKernel H F rs a).mp ha; exact ⟨e,he,.one h⟩
  · rintro ⟨e,he,h⟩; have back {x y : S} (p : Chain (Tau D N) x y) : N y → N x := by
      induction p with | one z => exact preserves H F (symmTau z) | more _ z ih => exact fun hy => ih (preserves H F (symmTau z) hy)
    exact back h (F.full e he)
include H in
theorem leftTau {a b} (h : Tau D N a b) (v : S) : Tau D N (v ⋆ a) (v ⋆ b) := by
  cases h with | gen l r a b ha hb eq =>
    let next := some (l.elim v (D.m v))
    have law (z : S) : v ⋆ ctx D.m l r z = ctx D.m next r z := by
      cases l <;> cases r <;> simp [ctx,next,act,H.assoc]
    rw [law,law]; exact .gen next r a b ha hb eq
include H in
theorem rightTau {a b} (h : Tau D N a b) (v : S) : Tau D N (a ⋆ v) (b ⋆ v) := by
  cases h with | gen l r a b ha hb eq =>
    let next := some (r.elim v (fun y => y ⋆ v))
    have law (z : S) : ctx D.m l r z ⋆ v = ctx D.m l next z := by
      cases r <;> simp [ctx,next,act,H.assoc]
    rw [law,law]; exact .gen l next a b ha hb eq
private theorem cat {R : S → S → Prop} {a b c} (h : Chain R a b) (k : Chain R b c) : Chain R a c := by induction k with | one v => exact .more h v | more _ v ih => exact .more ih v
private theorem cmap {R : S → S → Prop} (f : S → S) (hf : ∀ {a b}, R a b → R (f a) (f b)) {a b} (h : Chain R a b) : Chain R (f a) (f b) := by induction h with | one z => exact .one (hf z) | more _ z ih => exact .more ih (hf z)
def lambda (H : Laws D) (F : NormalSub (m:=D.m) D.st D.pl N) : Cg D.m where
  r := Chain (Tau D N)
  iseqv := ⟨fun a => .one (reflTau F a),by intro a b p; induction p with | one z => exact .one (symmTau z) | more _ z ih => exact cat (.one (symmTau z)) ih,cat⟩
  comp := fun {a b c d} h k => cat (cmap (R:=Tau D N) (fun x => x ⋆ c) (fun {_ _} z => rightTau H z c) h) (cmap (R:=Tau D N) (D.m b) (fun {_ _} z => leftTau H z b) k)
theorem generated_min (C : Cg D.m) (contains : ∀ {a b}, Tau D N a b → C.r a b) : Incl (lambda H F) C := by
  intro a b p; change Chain (Tau D N) a b at p
  induction p with | one z => exact contains z | more _ z ih => exact C.iseqv.trans ih (contains z)
theorem below_same_kernel (C : Cg D.m) (hc : Good C) (rs : ∀ x, Rtilde D.m x (D.pl x))
    (kn : ∀ x, N x → Kernel C x) : Incl (lambda H F) C := by
  have canon {x} (hx : N x) : C.r x (D.pl x) := by
    obtain ⟨e,he,h⟩ := kn x hx
    have z := C.comp (C.iseqv.refl e) h; rw [he] at z
    have t := (((tests_iff C).mpr hc).2 (rs x) e (by rw [he]; exact C.iseqv.refl _)).mp (C.iseqv.trans z (C.iseqv.symm h))
    rw [H.comm he (D.ipl x)] at t
    have l := C.comp (C.iseqv.refl (D.pl x)) h; rw [D.unitL] at l
    exact C.iseqv.trans l t
  apply generated_min H F C; intro a b h
  cases h with | gen l r x y hx hy eq =>
    have hx' := canon hx; rw [eq] at hx'; have k := C.iseqv.trans hx' (C.iseqv.symm (canon hy))
    cases l <;> cases r <;> first | exact k | exact C.comp k (C.iseqv.refl _) | exact C.comp (C.iseqv.refl _) k | exact C.comp (C.comp (C.iseqv.refl _) k) (C.iseqv.refl _)
end ThesisAudit.KernelMeet.TauAudit
