module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.KernelRigidity
public import Nyll.EtaleFundamentalGroups.GeometricFiber.MarkedArithmeticPreimage

/-! # Restriction to a Galois subgroup detects geometric inner comparison

The actual preimages have the same geometric kernels as the original groups.
Restricting the marking therefore retains and, for a center-free target
kernel, detects geometric inner equivalence.
-/

@[expose] public section

open ProCGroups

namespace AnabelianGeometry.ArithmeticIsomorphisms

variable {P Q Γ : Type*}
    [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]
    [Group Γ] [TopologicalSpace Γ]
    (p : P →ₜ* Γ) (q : Q →ₜ* Γ) (H : Subgroup Γ)

/-- Restrict both the marked equivalence and the codomain of its label map. -/
def OverQuotientEquiv.restrictPreimage
    (e : OverQuotientEquiv p.toMonoidHom q.toMonoidHom) :
    OverQuotientEquiv (ContinuousMonoidHom.restrictPreimage p H).toMonoidHom
      (ContinuousMonoidHom.restrictPreimage q H).toMonoidHom :=
  ⟨markedArithmeticPreimageEquiv e.val p.toMonoidHom q.toMonoidHom e.property H,
    fun x => Subtype.ext (e.property x.val)⟩

/-- The geometric inner relation is reflected by the actual restriction to any
Galois subgroup if the actual target geometric kernel has trivial center. -/
theorem geometricInnerRelated_restrictPreimage_iff [IsTopologicalGroup Q]
    (e f : OverQuotientEquiv p.toMonoidHom q.toMonoidHom)
    (hc : Subgroup.center q.toMonoidHom.ker = ⊥) :
    GeometricInnerRelated (OverQuotientEquiv.restrictPreimage p q H e)
        (OverQuotientEquiv.restrictPreimage p q H f) ↔ GeometricInnerRelated e f := by
  constructor
  · rintro ⟨z, hz, he⟩
    apply geometricInnerRelated_of_kernel_conjugate e f hc z.val
      (congrArg Subtype.val hz)
    intro x
    let y : H.comap p.toMonoidHom := ⟨x.val, by
      change p x.val ∈ H
      exact x.property.symm ▸ H.one_mem⟩
    exact congrArg Subtype.val (he y)
  · rintro ⟨z, hz, he⟩
    let c : H.comap q.toMonoidHom := ⟨z, by
      change q z ∈ H
      exact hz.symm ▸ H.one_mem⟩
    exact ⟨c, Subtype.ext hz, fun x => Subtype.ext (he x.val)⟩

end AnabelianGeometry.ArithmeticIsomorphisms
