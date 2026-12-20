import ThesisAudit.TauClosure
namespace ThesisAudit.KernelMeet
open TraceFormula TauAudit
variable {S : Type u} {m : S → S → S}
def goodClosure (R : S → S → Prop) : Cg m := meet (fun i : {C : Cg m // Good C ∧ ∀ {a b}, R a b → C.r a b} => i.val)
theorem goodClosure_spec (R : S → S → Prop) : Good (goodClosure (m:=m) R) ∧ (∀ {a b}, R a b → (goodClosure (m:=m) R).r a b) ∧ ∀ C : Cg m, Good C → (∀ {a b}, R a b → C.r a b) → Incl (goodClosure R) C := by
  refine ⟨meet_good _ (fun i => i.property.1),?_,?_⟩
  · intro a b h i; exact i.property.2 h
  · intro C hc h a b z; exact z ⟨C,hc,h⟩
private theorem monoKer {A B : Cg m} (h : Incl A B) {x} : Kernel A x → Kernel B x := fun ⟨e,he,z⟩ => ⟨e,he,h z⟩
variable (B : GreenBase m) (W : TypeA B) (C : Cg m) (hc : Good C)
noncomputable def kernelLambda : Cg m := lambda (baseLaws B W C hc) (kernel_normal B W C hc)
theorem closure_is_k : ∀ x y, (goodClosure (m:=m) (kernelLambda B W C hc).r).r x y ↔ (k C).r x y := by
  let D := baseData B W C hc
  let H := baseLaws B W C hc
  let F := kernel_normal B W C hc
  let L := kernelLambda B W C hc
  let V : Cg m := goodClosure L.r
  have rs (a : S) : Rtilde m a (D.pl a) := (B.right a).choose_spec.2
  have ks := kernelStep_spec B C hc
  have vs := goodClosure_spec (m:=m) L.r
  have lk : Incl L (k C) := below_same_kernel H F (k C) ks.1 rs (fun x z => (ks.2.1 x).mpr z)
  have vk : Incl V (k C) := vs.2.2 _ ks.1 (fun z => lk z)
  have kv : Incl (k C) V := ks.2.2 _ vs.1 (fun x => ⟨fun z => (ks.2.1 x).mp (monoKer vk z),fun z => monoKer (A:=L) (B:=V) (fun {_ _} h => vs.2.1 h) ((chainKernel H F rs x).mp z)⟩)
  exact fun x y => ⟨fun z => vk z,fun z => kv z⟩
end ThesisAudit.KernelMeet
