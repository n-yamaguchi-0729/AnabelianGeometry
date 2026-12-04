/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Pi1.Tame.RelativePrimaryCharacterDescent
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.TameCoverProperKernelAtPoint
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.ProperCharacteristicPrimaryTorsion
public import Nyll.EtaleFundamentalGroups.GaloisCovers.PerfectOpenCoverSquare
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSubgroupFundamentalGroup
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildGeometricCharacters

/-!
# Characteristic-primary torsion for every original tame open subgroup

An arbitrary original tame open subgroup is realized by its actual connected cover. Its
primary characters descend to the constructed proper curve by actual relative cover
extension. Proper Witt lifts descend back through the original tame subgroup map because the
full restricted original wild kernel is killed on that same proper curve. This proves the
needed reverse kernel condition geometrically, without torsion descent through arbitrary
quotients.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AlgebraicGeometry.FiniteEtale ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace AnabelianGeometry

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth
attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  (M : CurveModel K F) {X : Scheme}
  [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
  (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
  (p : ℕ) [Fact p.Prime] [CharP K p]

local notation "η" => X.genericExtensionMorphism (SeparableClosure X.functionField)
local notation "G" => π₁ᵗ(M.toBase, j, η)

local instance (n : ℕ) : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩

/-- Every characteristic-primary character of every actual tame open
subgroup lifts to the next cyclic power. -/
theorem exists_tame_openSubgroup_primePower_character_lift
    (H : OpenSubgroup G) (n : ℕ)
    (χ : H.toSubgroup →ₜ* Multiplicative (ZMod (p ^ n))) :
    ∃ ψ : H.toSubgroup →ₜ* Multiplicative (ZMod (p ^ (n + 1))),
      ∀ g, ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
        (ψ g).toAdd = (χ g).toAdd := by
  have : CompactSpace H.toSubgroup := H.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  let f := tameProjection M.toBase j η
  let P := H.comap f.toMonoidHom f.continuous_toFun
  obtain ⟨B, hB, y, hy, e0, he0⟩ :=
    exists_connectedCover_lift_fundamentalGroup_equiv_openSubgroup η P
  have : ConnectedSpace B.left := hB
  have : IsConnected B := isConnected_of_connectedSpace_left B
  have : IsIntegral B.left := isIntegral_left_of_isConnected_finiteEtale B
  have : IsNormalIntegral B.left := isNormalIntegral_left_of_isConnected_finiteEtale B
  have : IsLocallyNoetherian B.left := isLocallyNoetherian_left_finiteEtale B
  have : IsFiniteEtale B.hom := B.prop
  have : CompactSpace B.left :=
    QuasiCompact.compactSpace_of_compactSpace (X := B.left) (Y := X) B.hom
  have : IsIntegral ((Functor.id Scheme).obj B.left) := inferInstanceAs (IsIntegral B.left)
  have : IsIntegral ((Functor.fromPUnit X).obj B.right) := inferInstanceAs (IsIntegral X)
  have : Surjective B.hom := IsFiniteEtale.surjective B.hom
  let e : π₁ᵉᵗ(y) ≃ₜ* H.toSubgroup.comap f.toMonoidHom := e0
  let i := pointedFundamentalGroupHom B.hom y η hy
  have he : ∀ b, (e b).val = i b := fun b =>
    (he0 b).trans (pointedFundamentalGroupHom_apply B.hom y η hy b).symm
  let q : π₁ᵉᵗ(y) →ₜ* H.toSubgroup :=
    (ContinuousMonoidHom.restrictPreimage f H.toSubgroup).comp
      (e : π₁ᵉᵗ(y) →ₜ* H.toSubgroup.comap f.toMonoidHom)
  have hq : Function.Surjective q :=
    (ContinuousMonoidHom.restrictPreimage_surjective f
      (tameProjection_surjective M.toBase j η) H.toSubgroup).comp e.surjective
  have hBmono : trivialMonodromy (fiber η) f.toMonoidHom.ker B := by
    let z := (fiberObjEquivHom η B).symm (Over.homMk y hy)
    apply trivialMonodromy_of_normal_le_stabilizer (fiber η) f.toMonoidHom.ker B z
    intro a ha
    rw [← pointedFundamentalGroupHom_range_eq_stabilizer B y η hy]
    have haP : a ∈ H.toSubgroup.comap f.toMonoidHom := by
      change f a ∈ H.toSubgroup
      have ha' : f a = 1 := ha
      rw [ha']
      exact H.one_mem
    obtain ⟨b, hb⟩ := e.surjective ⟨a, haP⟩
    exact ⟨b, (he b).symm.trans (congrArg Subtype.val hb)⟩
  have htame : IsTame M.toBase j B := by
    change trivialMonodromy (fiber η)
      (boundaryWildKernel K X.functionField (SeparableClosure X.functionField)
        M.toBase j (X.fromSpecStalk (genericPoint X))) B
    rw [← tameProjection_ker M.toBase j]
    exact hBmono
  let cB := B.hom ≫ j ≫ M.toBase
  let : Algebra K B.left.functionField := (baseToFunctionField cB).toAlgebra
  obtain ⟨N, d, k, hd, hdFinite, hkOpen, hk, hkBoundary⟩ :=
    exists_open_cover_curveModel_square_boundary_of_perfectField M j B
  have : IsFinite d := hdFinite
  have : IsOpenImmersion k := hkOpen
  have : QuasiSeparatedSpace N.C := quasiSeparatedSpace_of_quasiSeparated N.toBase
  have : QuasiCompact k := quasiCompact_of_compactSpace k
  have hdSurj : Function.Surjective d :=
    surjective_finite_extension_of_open_square j B.hom B.hom.surjective k d hk
  have hD : IsPGroup p (Multiplicative (ZMod (p ^ n))) := by
    apply isPGroup_iff_pow_pow_eq_one.mpr
    intro b
    refine ⟨n, ?_⟩
    change (p ^ n) • b.toAdd = 0
    simp only [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨θ, hθ⟩ := exists_relative_primary_character_descent M N j H.toSubgroup
    B y hy e he d hd hdSurj k hk hkBoundary p hD χ
  have : IsCurveOver K B.left.functionField :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one
      N.toBase N.ffEquiv N.ffEquiv_algebraMap
  obtain ⟨θ', hθ'⟩ := exists_proper_curve_primePower_character_lift N p (y ≫ k) n θ
  have hrev : f.toMonoidHom.ker.comap i.toMonoidHom ≤
      (fundamentalGroupHom k y).toMonoidHom.ker :=
    tameCover_projection_kernel_le_proper_kernel M N j B htame d hd k hk y hy
  obtain ⟨ψ, hψ⟩ := exists_continuous_factor_of_surjective q hq
    (θ'.comp (fundamentalGroupHom k y)) (by
      intro b hb
      have hfb : f (i b) = 1 := by
        have hqb : f (e b).val = 1 := congrArg Subtype.val hb
        exact (congrArg f (he b)).symm.trans hqb
      have hkb : fundamentalGroupHom k y b = 1 := hrev hfb
      change θ' (fundamentalGroupHom k y b) = 1
      rw [hkb, map_one])
  refine ⟨ψ, fun a => ?_⟩
  obtain ⟨b, rfl⟩ := hq a
  have hψb : ψ (q b) = θ' (fundamentalGroupHom k y b) := DFunLike.congr_fun hψ b
  have hθb : θ (fundamentalGroupHom k y b) = χ (q b) := DFunLike.congr_fun hθ b
  rw [hψb]
  exact (hθ' (fundamentalGroupHom k y b)).trans (congrArg Multiplicative.toAdd hθb)

/-- Every original tame open subgroup has no characteristic-p torsion in
its maximal abelian pro-p quotient. -/
theorem tame_openSubgroup_abelianProP_eq_one_of_pow_prime
    (H : OpenSubgroup G) (a : AbelianProPQuotient p H.toSubgroup) (ha : a ^ p = 1) :
    a = 1 := by
  have : CompactSpace H.toSubgroup := H.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  apply eq_one_of_prime_pow_of_character_lifts
    (AbelianProPQuotient.hasOpenNormalBasisInClass p H.toSubgroup) _ a ha
  intro n χ
  obtain ⟨ψ, hψ⟩ := exists_tame_openSubgroup_primePower_character_lift M j p H n
    (χ.comp (AbelianProPQuotient.mk p H.toSubgroup))
  refine ⟨AbelianProPQuotient.liftPrimePowerCharacter p (n + 1) ψ, fun q => ?_⟩
  obtain ⟨g, rfl⟩ := AbelianProPQuotient.surjective_mk p H.toSubgroup q
  exact hψ g

/-- Every original tame open subgroup has no characteristic-prime torsion
in its full topological abelianization. -/
theorem tame_openSubgroup_abelianization_eq_one_of_pow_prime
    (H : OpenSubgroup G) (a : TopologicalAbelianization H.toSubgroup) (ha : a ^ p = 1) :
    a = 1 := by
  have : CompactSpace H.toSubgroup := H.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  have : TotallyDisconnectedSpace (TopologicalAbelianization H.toSubgroup) :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator H.toSubgroup) (Subgroup.isClosed_closedCommutator _)
  apply eq_one_of_prime_torsion_of_primaryQuotient_eq_one a ha
  let q := QuotientGroup.mk'
    (proCResidualCore (FiniteGroupClass.pGroup p) (TopologicalAbelianization H.toSubgroup))
  apply tame_openSubgroup_abelianProP_eq_one_of_pow_prime M j p H (q a)
  change q a ^ p = 1
  rw [← map_pow, ha, map_one]

end AnabelianGeometry
