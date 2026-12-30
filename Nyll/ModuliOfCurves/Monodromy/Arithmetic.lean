/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Monodromy.Pullback
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CommonArithmeticPointGeometricEquiv

/-!
# The continuous outer Galois representation of a geometric fiber

Conjugation in the arithmetic exact sequence acts on the original geometric
fundamental group up to inner automorphisms. We identify the representative
given by any arithmetic lift and compare two geometric points projecting to
the same arithmetic point. No rational point of the scheme is required.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Monodromy

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.ContinuousAut

universe u v w

/-- Conjugating an outer class twice is transport along the composite. -/
theorem outerCongr_trans {G : Type u} {H : Type v} {P : Type w}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (e : G ≃ₜ* H) (d : H ≃ₜ* P) (a : Outer G) :
    outerCongr d (outerCongr e a) = outerCongr (e.trans d) a := by
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (innerSubgroup G) a
  rw [outerCongr_mk, outerCongr_mk, outerCongr_mk]
  apply congrArg (QuotientGroup.mk' _)
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  rfl

variable (k L : Type u) [Field k] [Field L] [Algebra k L] [IsSepClosure k L]
  (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
  (f : X ⟶ Spec (.of k))

variable [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (xi : Spec (.of Ω) ⟶ Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)

/-- Outer Galois representation on the full geometric fundamental group,
with the finite characteristic quotient topology on the automorphism group. -/
def geometricOuterAction : (L ≃ₐ[k] L) →ₜ* Outer (Aut (fiber xi)) := by
  let : IsSepClosed L := IsSepClosure.sep_closed k
  let : ConnectedSpace X := connectedSpace_of_connected_constantField k L f
  let : T2Space (L ≃ₐ[k] L) := krullTopology_t2
  let a := arithmeticFundamentalGroupHom k L f (xi ≫ Limits.pullback.snd _ f)
  let : CompactSpace a.toMonoidHom.ker :=
    (ContinuousMonoidHom.isClosed_ker a).isClosedEmbedding_subtypeVal.compactSpace
  let e := geometricFundamentalGroupKernelEquiv k L X f xi
  have h := arithmetic_exactSequence_of_isSepClosure k L X f xi
  exact (ContinuousMonoidHom.ofClass (outerCongr e.symm)).comp
    (quotientOuterAction a h.2.1)

/-- Any arithmetic lift acts by its conjugation on the geometric kernel. -/
theorem geometricOuterAction_lift (g : Aut (fiber (xi ≫ Limits.pullback.snd _ f))) :
    let a := arithmeticFundamentalGroupHom k L f (xi ≫ Limits.pullback.snd _ f)
    let e := geometricFundamentalGroupKernelEquiv k L X f xi
    geometricOuterAction k L X f xi (a g) =
      outerCongr e.symm (QuotientGroup.mk' (innerSubgroup a.toMonoidHom.ker)
        (normalConjugation a.toMonoidHom.ker g)) := by
  intro a e
  let : IsSepClosed L := IsSepClosure.sep_closed k
  let : ConnectedSpace X := connectedSpace_of_connected_constantField k L f
  let : T2Space (L ≃ₐ[k] L) := krullTopology_t2
  let : CompactSpace a.toMonoidHom.ker :=
    (ContinuousMonoidHom.isClosed_ker a).isClosedEmbedding_subtypeVal.compactSpace
  have h := arithmetic_exactSequence_of_isSepClosure k L X f xi
  exact congrArg (outerCongr e.symm) (quotientOuterAction_apply a h.2.1 g)

private theorem geometricOuterAction_lift_at (z : Spec (.of Ω) ⟶ X)
    (h : xi ≫ Limits.pullback.snd _ f = z)
    (g : Aut (fiber z)) :
    let a := arithmeticFundamentalGroupHom k L f z
    let e : Aut (fiber xi) ≃ₜ* (arithmeticFundamentalGroupHom k L f z).toMonoidHom.ker :=
      h ▸ geometricFundamentalGroupKernelEquiv k L X f xi
    geometricOuterAction k L X f xi (a g) =
      outerCongr e.symm (QuotientGroup.mk' (innerSubgroup a.toMonoidHom.ker)
        (normalConjugation a.toMonoidHom.ker g)) := by
  subst z
  exact geometricOuterAction_lift k L X f xi g

/-- The two geometric groups compared through their common arithmetic point
have the same outer action under the canonical kernel comparison. -/
theorem geometricOuterAction_commonPoint
    (eta : Spec (.of Ω) ⟶ Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)
    (z : Spec (.of Ω) ⟶ X) (hxi : xi ≫ Limits.pullback.snd _ f = z)
    (heta : eta ≫ Limits.pullback.snd _ f = z) (γ : L ≃ₐ[k] L) :
    outerCongr (commonArithmeticPointGeometricEquiv k L X f xi eta z hxi heta)
      (geometricOuterAction k L X f xi γ) = geometricOuterAction k L X f eta γ := by
  have hsurj : Function.Surjective (arithmeticFundamentalGroupHom k L f z) := by
    subst z
    exact (arithmetic_exactSequence_of_isSepClosure k L X f xi).2.1
  obtain ⟨g, rfl⟩ := hsurj γ
  let D := (arithmeticFundamentalGroupHom k L f z).toMonoidHom.ker
  let e : Aut (fiber xi) ≃ₜ* (arithmeticFundamentalGroupHom k L f z).toMonoidHom.ker :=
    hxi ▸ geometricFundamentalGroupKernelEquiv k L X f xi
  let d : Aut (fiber eta) ≃ₜ* (arithmeticFundamentalGroupHom k L f z).toMonoidHom.ker :=
    heta ▸ geometricFundamentalGroupKernelEquiv k L X f eta
  let a : Outer D := QuotientGroup.mk' _ (normalConjugation D g)
  rw [geometricOuterAction_lift_at k L X f xi z hxi g,
    geometricOuterAction_lift_at k L X f eta z heta g]
  change outerCongr (e.trans d.symm) (outerCongr e.symm a) = outerCongr d.symm a
  have he : e.symm.trans (e.trans d.symm) = d.symm := by
    apply ContinuousMulEquiv.ext
    intro x
    exact congrArg d.symm (e.apply_symm_apply x)
  rw [outerCongr_trans, he]

end Nyll.ModuliOfCurves.Monodromy
