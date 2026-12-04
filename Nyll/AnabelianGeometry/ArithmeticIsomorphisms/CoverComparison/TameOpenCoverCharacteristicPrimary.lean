/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Pi1.Tame.RelativePrimaryCharacterDescent
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.TameCoverProperKernelAtPoint
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.TameMixedInertiaArithmeticIndices
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildGeometricCharacters
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.TameAbelianProPComparison

/-! # Characteristic-primary abelian groups of tame open subgroups -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.FiniteEtale ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace EtaleFundamentalGroups.Tame

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {K F E : Type} [Field K] [IsAlgClosed K] [Field F] [Field E] [Algebra K F] [Algebra K E]
    (M : CurveModel K F) (N : CurveModel K E)
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    [QuasiSeparatedSpace X] (j : X ⟶ M.C) [IsOpenImmersion j]

local notation "η" => X.genericExtensionMorphism (SeparableClosure X.functionField)
local notation "f" => tameProjection M.toBase j η

/-- The actual compactification map induces a primary isomorphism from the
original tame open subgroup. Its values use the selected point of the same
cover. -/
theorem exists_tameOpenCoverCharacteristicPrimaryEquiv
    (H : OpenSubgroup (π₁ᵗ(M.toBase, j, η)))
    (B : FiniteEtale X) [IsConnected B] [ConnectedSpace B.left]
    [IsIntegral B.left] [IsNormalIntegral B.left] [IsLocallyNoetherian B.left]
    (y : Spec (.of (SeparableClosure X.functionField)) ⟶ B.left) (hy : y ≫ B.hom = η)
    (e : π₁ᵉᵗ(y) ≃ₜ* H.toSubgroup.comap (ContinuousMonoidHom.toMonoidHom f))
    (he : ∀ b, (e b).val = pointedFundamentalGroupHom B.hom y η hy b)
    (d : N.C ⟶ M.C) (hd : d ≫ M.toBase = N.toBase)
    [IsFinite d] (hdSurj : Function.Surjective d)
    (k : B.left ⟶ N.C) [IsOpenImmersion k] [QuasiCompact k] [QuasiSeparated k]
    (hk : k ≫ d = B.hom ≫ j)
    (hkBoundary : ∀ z : N.C, z ∉ Set.range k ↔ d z ∉ Set.range j)
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    let q := (ContinuousMonoidHom.restrictPreimage f H.toSubgroup).comp
      (e : π₁ᵉᵗ(y) →ₜ* H.toSubgroup.comap (ContinuousMonoidHom.toMonoidHom f))
    ∃ A : AbelianProPQuotient p H.toSubgroup ≃ₜ* AbelianProPQuotient p (π₁ᵉᵗ(y ≫ k)),
      ∀ g : π₁ᵉᵗ(y), A (AbelianProPQuotient.mk p H.toSubgroup (q g)) =
        AbelianProPQuotient.mk p (π₁ᵉᵗ(y ≫ k)) (fundamentalGroupHom k y g) := by
  intro q
  have : CompactSpace H.toSubgroup := H.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  let i := pointedFundamentalGroupHom B.hom y η hy
  have hq : Function.Surjective q :=
    (ContinuousMonoidHom.restrictPreimage_surjective f
      (tameProjection_surjective M.toBase j η) H.toSubgroup).comp e.surjective
  have htame : IsTame M.toBase j B := by
    let z := (fiberObjEquivHom η B).symm (Over.homMk y hy)
    apply isTame_of_tameProjection_ker_le_stabilizer M.toBase j B η z
    rw [← pointedFundamentalGroupHom_range_eq_stabilizer B y η hy]
    intro a ha
    have haH : a ∈ H.toSubgroup.comap (ContinuousMonoidHom.toMonoidHom f) := by
      change f a ∈ H.toSubgroup
      have ha' : f a = 1 := ha
      rw [ha']
      exact H.one_mem
    obtain ⟨g, hg⟩ := e.surjective ⟨a, haH⟩
    exact ⟨g, (he g).symm.trans (congrArg Subtype.val hg)⟩
  let m := fundamentalGroupHom k y
  have hproper : q.toMonoidHom.ker ≤ m.toMonoidHom.ker := by
    have hrev := tameCover_projection_kernel_le_proper_kernel M N j B htame d hd k hk y hy
    intro g hg
    have hfg : f (e g).val = 1 := congrArg Subtype.val hg
    have hfi : f (i g) = 1 := (congrArg f (he g)).symm.trans hfg
    exact hrev hfi
  obtain ⟨b, hb⟩ := exists_continuous_factor_of_surjective q hq m hproper
  have hbg (g : π₁ᵉᵗ(y)) : b (q g) = m g := DFunLike.congr_fun hb g
  have : IsLocallyNoetherian N.C := LocallyOfFiniteType.isLocallyNoetherian N.toBase
  have : IsNormalIntegral N.C := by
    have : Smooth N.toBase := SmoothOfRelativeDimension.smooth 1 N.toBase
    have : IsIntegrallyClosed Γ(Spec (.of K), ⊤) :=
      IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
    exact IsNormalIntegral.of_stalks N.C
      (fun z => (Smooth.isDomain_and_isIntegrallyClosed_stalk N.toBase z).2)
  have hm : Function.Surjective m := fundamentalGroupHom_surjective_of_isOpenImmersion k y
  have hbSurj : Function.Surjective b := by
    intro a
    obtain ⟨g, rfl⟩ := hm a
    exact ⟨q g, hbg g⟩
  have hker : b.toMonoidHom.ker ≤ AbelianProPQuotient.kernel p H.toSubgroup := by
    intro a ha
    change AbelianProPQuotient.mk p H.toSubgroup a = 1
    by_contra hne
    let D := AbelianProPQuotient p H.toSubgroup
    let hD := AbelianProPQuotient.hasOpenNormalBasisInClass p H.toSubgroup
    obtain ⟨V, hV⟩ := hD.exists_openNormalSubgroupInClass_not_mem hne
    let T := D ⧸ (V.1 : Subgroup D)
    let : Finite T := V.2.1
    let χ : H.toSubgroup →ₜ* T := V.1.quotientProj.comp (AbelianProPQuotient.mk p H.toSubgroup)
    obtain ⟨ψ, hψ⟩ := exists_relative_primary_character_descent
      M N j H.toSubgroup B y hy e he d hd hdSurj k hk hkBoundary p V.2.2 χ
    obtain ⟨g, rfl⟩ := hq a
    have hzero : m g = 1 := (hbg g).symm.trans ha
    have hval : ψ (m g) = χ (q g) := DFunLike.congr_fun hψ g
    have hχ : χ (q g) = 1 := hval.symm.trans ((congrArg ψ hzero).trans (map_one ψ))
    exact hV ((OpenNormalSubgroup.mem_ker_quotientProj (U := V.1)).mp hχ)
  let A := AbelianProPQuotient.equivOfSurjectiveKernelLe p b hbSurj hker
  refine ⟨A, fun g => ?_⟩
  change AbelianProPQuotient.mk p _ (b (q g)) = AbelianProPQuotient.mk p _ (m g)
  exact congrArg (AbelianProPQuotient.mk p _) (hbg g)

end EtaleFundamentalGroups.Tame
