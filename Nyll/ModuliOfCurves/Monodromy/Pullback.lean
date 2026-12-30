/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Categorical.ProfinitePullbacks
public import Nyll.ProCGroups.Topologies.ContinuousOuterCongr

/-!
# Pulling back the outer monodromy of a profinite extension

The outer action of the base group of an extension is compatible with a
morphism of extensions inducing an isomorphism on the kernels. For the
concrete topological fiber product we construct this isomorphism, so the
specialization formula requires neither a section nor a choice of lifts.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Monodromy

open ProCGroups ProCGroups.ContinuousAut ProCGroups.Categorical
open ProCGroups.Categorical.TopologicalFiberProduct

universe u v w t

section Natural

variable {P : Type u} {Q : Type v} {G : Type w} {H : Type t}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
  [Group G] [TopologicalSpace G] [T2Space G]
  [Group H] [TopologicalSpace H] [T2Space H]

/-- A commuting square of extensions transports outer actions along the
induced continuous isomorphism on the kernels. -/
theorem outerAction_natural
    (π : P →ₜ* G) (ρ : Q →ₜ* H)
    (hπ : Function.Surjective π) (hρ : Function.Surjective ρ)
    [CompactSpace π.toMonoidHom.ker] [CompactSpace ρ.toMonoidHom.ker]
    (f : P →ₜ* Q) (g : G →ₜ* H) (hsq : ∀ x, ρ (f x) = g (π x))
    (e : π.toMonoidHom.ker ≃ₜ* ρ.toMonoidHom.ker)
    (he : ∀ x, (e x).val = f x.val) (γ : G) :
    outerCongr e (quotientOuterAction π hπ γ) = quotientOuterAction ρ hρ (g γ) := by
  obtain ⟨x, rfl⟩ := hπ γ
  rw [quotientOuterAction_apply, ← hsq, quotientOuterAction_apply]
  change outerCongr e (QuotientGroup.mk' _ (normalConjugation _ x)) =
    QuotientGroup.mk' _ (normalConjugation _ (f x))
  rw [outerCongr_mk]
  apply congrArg (QuotientGroup.mk' _)
  apply Subtype.ext
  apply MulEquiv.ext
  intro y
  obtain ⟨z, rfl⟩ := e.surjective y
  change e ((normalConjugation _ x).val (e.symm (e z))) =
    (normalConjugation _ (f x)).val (e z)
  rw [e.symm_apply_apply]
  apply Subtype.ext
  rw [he]
  change f (x * z.val * x⁻¹) = f x * (e z).val * (f x)⁻¹
  rw [he, map_mul, map_mul, map_inv]

end Natural

variable {P G H : Type u} [Group P] [Group G] [Group H]
  [TopologicalSpace P] [TopologicalSpace G] [TopologicalSpace H]
  (π : P →ₜ* G) (g : H →ₜ* G)

/-- The kernel of the second projection of the pullback identifies
topologically with the original kernel via the first projection. -/
def pullbackKernelEquiv :
    (snd π g).toMonoidHom.ker ≃ₜ* π.toMonoidHom.ker where
  toFun x := ⟨x.val.val.1, by
    have hp : π x.val.val.1 = g x.val.val.2 := x.val.property
    have hx : x.val.val.2 = 1 := x.property
    change π x.val.val.1 = 1
    rw [hp, hx, map_one]⟩
  invFun x := ⟨⟨(x.val, 1), by
    change π x.val = g 1
    rw [map_one]
    exact x.property⟩, rfl⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (show x.val.val.2 = 1 from x.property).symm
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtypeVal.prodMk continuous_const

theorem pullbackKernelEquiv_apply (x : (snd π g).toMonoidHom.ker) :
    (pullbackKernelEquiv π g x).val = fst π g x.val := rfl

variable [IsTopologicalGroup P] [IsTopologicalGroup H]
  [CompactSpace P] [CompactSpace H] [T2Space G] [T2Space H]

/-- Specializing the extension along a continuous homomorphism restricts its
outer monodromy to that homomorphism. The map of base groups may have a kernel. -/
theorem outerAction_pullback (hπ : Function.Surjective π) (γ : H) :
    let _ : CompactSpace π.toMonoidHom.ker :=
      (ContinuousMonoidHom.isClosed_ker π).isClosedEmbedding_subtypeVal.compactSpace
    let _ : CompactSpace (snd π g).toMonoidHom.ker :=
      (ContinuousMonoidHom.isClosed_ker (snd π g)).isClosedEmbedding_subtypeVal.compactSpace
    outerCongr (pullbackKernelEquiv π g)
      (quotientOuterAction (snd π g) (pullbackSndCont_surjective_of_left_surjective π g hπ) γ) =
      quotientOuterAction π hπ (g γ) := by
  intro hker hker'
  exact outerAction_natural (snd π g) π (pullbackSndCont_surjective_of_left_surjective π g hπ)
    hπ (fst π g) g (fun x => x.property) (pullbackKernelEquiv π g)
    (pullbackKernelEquiv_apply π g) γ

end Nyll.ModuliOfCurves.Monodromy
