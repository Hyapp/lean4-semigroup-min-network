import ThesisAudit.GreenFoundation
namespace ThesisAudit.Connection
open TraceFormula
-- No congruence condition or type A law in this base.
structure Base (S : Type u) where
  m : S → S → S
  st : S → S
  pl : S → S
  assoc a b c : m (m a b) c = m a (m b c)
  comm {e f} : m e e = e → m f f = f → m e f = m f e
  si x : m (st x) (st x) = st x
  pi' x : m (pl x) (pl x) = pl x
  ls x : Lstar m x (st x)
  rs x : Rtilde m x (pl x)
variable {S : Type u} (B : Base S)
local infixl:70 " ⋆ " => B.m
def Below (p x : S) := x ⋆ x = x ∧ p ⋆ x = x
def alpha (a x : S) := B.st (x ⋆ a)
def beta (a y : S) := B.pl (a ⋆ y)
def TypeA := ∀ a e, e ⋆ e = e → a ⋆ alpha B a e = e ⋆ a ∧ beta B a e ⋆ a = a ⋆ e
-- Ambient functions are used only on the indicated principal ideals.
def Connects (a : S) (f : S → S) :=
  (∀ x, Below B (B.pl a) x → Below B (B.st a) (f x) ∧ x ⋆ a = a ⋆ f x) ∧
  (∀ y, Below B (B.st a) y → ∃ x, Below B (B.pl a) x ∧ f x = y) ∧
  ∀ x y, Below B (B.pl a) x → Below B (B.pl a) y → f x = f y → x = y
private theorem ur (a : S) : a ⋆ B.st a = a := (B.ls a (some _) none).mpr (B.si a)
private theorem ul (a : S) : B.pl a ⋆ a = a := (B.rs a _ (B.pi' a)).mpr (B.pi' a)
private theorem meet {x y} (hx : x ⋆ x = x) (hy : y ⋆ y = y) : x ⋆ y ⋆ (x ⋆ y) = x ⋆ y := by
  rw [← B.assoc,B.assoc x y x,B.comm hy hx,← B.assoc,hx,B.assoc,hy]
private theorem rmin {x f} (h : x ⋆ f = x) : B.st x ⋆ f = B.st x := (B.ls x (some f) none).mp h
private theorem lmin {x f} (hf : f ⋆ f = f) (h : f ⋆ x = x) : f ⋆ B.pl x = B.pl x := (B.rs x _ hf).mp h
private theorem sr (a e : S) (he : e ⋆ e = e) : B.st (a ⋆ e) = B.st a ⋆ e := by
  have h := rmin B (x:=a ⋆ e) (f:=B.st a ⋆ e) (by rw [B.assoc,← B.assoc e,B.comm he (B.si a),B.assoc,he,← B.assoc,ur])
  have k : B.st a ⋆ (e ⋆ B.st (a ⋆ e)) = B.st a ⋆ e := (B.ls a (some _) (some e)).mp (by change a ⋆ (e ⋆ B.st (a ⋆ e)) = _; rw [← B.assoc,ur]; rfl)
  rw [← B.assoc,B.comm (meet B (B.si a) he) (B.si _),h] at k; exact k
theorem unique_map {a f} (c : Connects B a f) {x} (hx : Below B (B.pl a) x) : f x = alpha B a x := by
  obtain ⟨hf,h⟩ := c.1 x hx
  unfold alpha; rw [h,sr B _ _ hf.1,hf.2]
theorem multiplicative {a f} (c : Connects B a f) {x y} (hx : Below B (B.pl a) x) (hy : Below B (B.pl a) y) : f (x ⋆ y) = f x ⋆ f y := by
  have hxy : Below B (B.pl a) (x ⋆ y) := ⟨meet B hx.1 hy.1,by rw [← B.assoc,hx.2]⟩
  obtain ⟨fx,ex⟩ := c.1 x hx; obtain ⟨fy,ey⟩ := c.1 y hy
  have h := (c.1 _ hxy).2.symm
  rw [B.assoc,ey,← B.assoc,ex,B.assoc] at h
  have z := (B.ls a (some (f (x ⋆ y))) (some (f x ⋆ f y))).mp h
  change B.st a ⋆ f (x ⋆ y) = B.st a ⋆ (f x ⋆ f y) at z
  rwa [(c.1 _ hxy).1.2,← B.assoc,fx.2] at z
-- The weaker-than-CC interface used in the paper is explicit here.
variable (pr : ∀ (e a : S), B.m e e = e → B.pl (B.m e a) = B.m e (B.pl a))
include pr in
theorem inverse_map {a f} (c : Connects B a f) {x} (hx : Below B (B.pl a) x) : beta B a (f x) = x := by
  unfold beta; rw [← (c.1 x hx).2,pr _ _ hx.1,B.comm hx.1 (B.pi' a),hx.2]
include pr in
theorem ic_iff : TypeA B ↔ ∀ a, ∃ f, Connects B a f := by
  constructor
  · intro w a
    have back (x) (hx : Below B (B.pl a) x) : beta B a (alpha B a x) = x := by
      unfold beta; rw [(w a x hx.1).1,pr _ _ hx.1,B.comm hx.1 (B.pi' a),hx.2]
    refine ⟨alpha B a,?_,?_,?_⟩
    · intro x hx; refine ⟨⟨B.si _,?_⟩,(w a x hx.1).1.symm⟩
      unfold alpha; rw [B.comm (B.si a) (B.si _)]; exact rmin B (by rw [B.assoc,ur])
    · intro y hy; refine ⟨beta B a y,⟨B.pi' _,?_⟩,?_⟩
      · exact lmin B (B.pi' a) (by rw [← B.assoc,ul])
      · unfold alpha; rw [(w a y hy.1).2,sr B _ _ hy.1,hy.2]
    · intro x y hx hy eq; exact (back x hx).symm.trans ((congrArg (beta B a) eq).trans (back y hy))
  · intro ic a e he; obtain ⟨f,c⟩ := ic a
    have hx : Below B (B.pl a) (B.pl a ⋆ e) := ⟨meet B (B.pi' a) he,by rw [← B.assoc,B.pi']⟩
    have hy : Below B (B.st a) (B.st a ⋆ e) := ⟨meet B (B.si a) he,by rw [← B.assoc,B.si]⟩
    constructor
    · have h := (c.1 _ hx).2; rw [unique_map B c hx] at h; unfold alpha at h ⊢
      rw [B.comm (B.pi' a) he,B.assoc,ul] at h; exact h.symm
    · obtain ⟨x,hx',eq⟩ := c.2.1 _ hy
      have z := inverse_map B pr c hx'; have h := (c.1 _ hx').2
      unfold beta at z ⊢; rw [eq,← B.assoc,ur] at z h; rw [z,h]
theorem ic_iff_cc (cc : ∀ {x y}, Rtilde B.m x y → ∀ z, Rtilde B.m (z ⋆ x) (z ⋆ y)) : TypeA B ↔ ∀ a, ∃ f, Connects B a f := by
  apply ic_iff B
  intro e a he
  have h := cc (B.rs a) e
  have id := meet B he (B.pi' a)
  have k := ((B.rs (e ⋆ a)) _ id).mp ((h _ id).mpr id)
  have l := (h _ (B.pi' _)).mp (ul B _)
  rw [B.comm id (B.pi' _)] at k
  exact k.symm.trans l
-- Both quantifiers range over the actual principal ideals, for every a.
def InjectivePair := ∀ a,
  (∀ x y, Below B (B.pl a) x → Below B (B.pl a) y → alpha B a x = alpha B a y → x = y) ∧
  (∀ x y, Below B (B.st a) x → Below B (B.st a) y → beta B a x = beta B a y → x = y)
-- Restrict the element itself before using injectivity. Do not assume type A here.
include pr in
theorem injective_to_A (h : InjectivePair B) : TypeA B := by
  intro a e he
  constructor
  · let b := a ⋆ B.st (e ⋆ a)
    have eb : e ⋆ b = e ⋆ a := by unfold b; rw [← B.assoc,ur]
    have sb : B.st b = B.st (e ⋆ a) := by
      unfold b; rw [sr B a _ (B.si _),B.comm (B.si a) (B.si _)]
      exact rmin B (by rw [B.assoc,ur])
    have hx : Below B (B.pl b) (B.pl b ⋆ e) := ⟨meet B (B.pi' b) he,by rw [← B.assoc,B.pi']⟩
    have hb : Below B (B.pl b) (B.pl b) := ⟨B.pi' _,B.pi' _⟩
    have eq := (h b).1 _ _ hx hb (by unfold alpha; rw [B.comm (B.pi' b) he,B.assoc,ul,eb,sb])
    change b = e ⋆ a
    calc
      b = (B.pl b ⋆ e) ⋆ b := by rw [eq,ul]
      _ = _ := by rw [B.comm (B.pi' b) he,B.assoc,ul,eb]
  · let b := B.pl (a ⋆ e) ⋆ a
    have be : b ⋆ e = a ⋆ e := by unfold b; rw [B.assoc,ul]
    have pb : B.pl b = B.pl (a ⋆ e) := by
      unfold b; rw [pr _ _ (B.pi' _),B.comm (B.pi' _) (B.pi' _)]
      exact lmin B (B.pi' a) (by rw [← B.assoc,ul])
    have hx : Below B (B.st b) (B.st b ⋆ e) := ⟨meet B (B.si b) he,by rw [← B.assoc,B.si]⟩
    have hb : Below B (B.st b) (B.st b) := ⟨B.si _,B.si _⟩
    have eq := (h b).2 _ _ hx hb (by unfold beta; rw [← B.assoc,ur,be,pb])
    change b = a ⋆ e
    calc
      b = b ⋆ (B.st b ⋆ e) := by rw [eq,ur]
      _ = _ := by rw [← B.assoc,ur,be]
include pr in
theorem A_to_inverse (w : TypeA B) (a : S) :
    (∀ x, Below B (B.pl a) x → beta B a (alpha B a x) = x) ∧
    (∀ y, Below B (B.st a) y → alpha B a (beta B a y) = y) := by
  constructor
  · intro x hx; unfold beta; rw [(w a x hx.1).1,pr _ _ hx.1,B.comm hx.1 (B.pi' a),hx.2]
  · intro y hy; unfold alpha; rw [(w a y hy.1).2,sr B _ _ hy.1,hy.2]
include pr in
theorem A_iff_injective : TypeA B ↔ InjectivePair B := by
  refine ⟨?_,injective_to_A B pr⟩
  intro w a; obtain ⟨l,r⟩ := A_to_inverse B pr w a
  exact ⟨fun x y hx hy z => (l x hx).symm.trans ((congrArg (beta B a) z).trans (l y hy)),
         fun x y hx hy z => (r x hx).symm.trans ((congrArg (alpha B a) z).trans (r y hy))⟩
include pr in
theorem both_hom (w : TypeA B) (a x y : S) (hx : x ⋆ x = x) (hy : y ⋆ y = y) :
    alpha B a (x ⋆ y) = alpha B a x ⋆ alpha B a y ∧ beta B a (x ⋆ y) = beta B a x ⋆ beta B a y := by
  constructor
  · change B.st (x ⋆ y ⋆ a) = B.st (x ⋆ a) ⋆ B.st (y ⋆ a)
    conv => lhs; rw [B.assoc,← (w a y hy).1,← B.assoc]
    exact sr B _ _ (B.si _)
  · change B.pl (a ⋆ (x ⋆ y)) = B.pl (a ⋆ x) ⋆ B.pl (a ⋆ y)
    conv => lhs; rw [← B.assoc,← (w a x hx).2,B.assoc]
    exact pr _ _ (B.pi' _)
end ThesisAudit.Connection
