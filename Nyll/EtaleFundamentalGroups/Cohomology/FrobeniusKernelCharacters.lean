/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.GroupCharacterTransport
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FrobeniusSourceLift
public import Nyll.EtaleCohomology.Frobenius.AdicH1Functoriality
public import Nyll.ProCGroups.Topologies.Conjugation

/-!
# Geometric Frobenius on characters of the original arithmetic kernel

The source-action formula extends scalars on the same integral character
module. The symmetry of the actual scheme pullback identifies the convention
used for arithmetic kernels with the convention used for trace Frobenius.
All comparisons retain their original scheme pullback maps.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical
open EtaleCohomology (finiteFieldFrobeniusRationalEllAdicCohomology
  finiteFieldFrobeniusRationalEllAdicCohomology_eq_inverseArithmetic)
open ProCGroups.Abelian
open scoped TensorProduct

namespace EtaleFundamentalGroups.Cohomology

/-- Pullback along an actual scheme isomorphism gives an isomorphism of
rational H¹, using the original inverse morphism and pullback composition. -/
def rationalEllAdicH1Iso {X Y : Scheme.{uGeom}} [ConnectedSpace X] [ConnectedSpace Y]
    {Ω : Type uGeom} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
    (ℓ : ℕ) [Fact ℓ.Prime] (e : X ≅ Y) :
    rationalEllAdicCohomology ℓ Y 1 ≃ₗ[ℚ_[ℓ]] rationalEllAdicCohomology ℓ X 1 :=
  LinearEquiv.ofLinearMap (rationalEllAdicCohomologyPullback ℓ e.hom 1)
    (rationalEllAdicCohomologyPullback ℓ e.inv 1)
    (by rw [← rationalEllAdicH1Pullback_comp ξ ℓ, e.hom_inv_id,
      rationalEllAdicH1Pullback_id ξ ℓ])
    (by rw [← rationalEllAdicH1Pullback_comp (ξ ≫ e.hom) ℓ, e.inv_hom_id,
      rationalEllAdicH1Pullback_id (ξ ≫ e.hom) ℓ])

section SourceAction

variable (k L : Type uGeom) [Field k] [Field L] [Algebra k L] [IsSepClosure k L]
  (X : Scheme.{uGeom}) [CompactSpace X] [QuasiSeparatedSpace X]
  (f : X ⟶ Spec (.of k))
  [ConnectedSpace ↑(Limits.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
  {Ω : Type uGeom} [Field Ω] [IsSepClosed Ω]
  (ξ : Spec (.of Ω) ⟶ Limits.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- The actual rational source action is scalar extension of inverse
arithmetic conjugation on integral kernel characters. -/
theorem rationalEllAdicH1GroupCharacter_sourcePullback
    (e : Spec (.of Ω) ≅ Spec (.of Ω))
    (θ : Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f ⟶
      Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)
    (hθ : θ ≫ Limits.pullback.snd _ f = Limits.pullback.snd _ f)
    (hpoint : e.hom ≫ ξ = ξ ≫ θ) :
    let π := FiniteEtale.arithmeticFundamentalGroupHom k L f (ξ ≫ Limits.pullback.snd _ f)
    let E := FiniteEtale.geometricFundamentalGroupKernelEquiv k L X f ξ
    let hz : e.hom ≫ (ξ ≫ Limits.pullback.snd _ f) = ξ ≫ Limits.pullback.snd _ f := by
      rw [← Category.assoc, hpoint, Category.assoc, hθ]
    let g : Aut (FiniteEtale.fiber (ξ ≫ Limits.pullback.snd _ f)) :=
      ⟨FiniteEtale.fiberSourceIso (ξ ≫ Limits.pullback.snd _ f) e ≪≫
        eqToIso (congrArg FiniteEtale.fiber hz)⟩
    let _moduleKernel := padicCharacterModule ℓ π.toMonoidHom.ker
    (rationalEllAdicH1GroupCharacterEquiv ξ ℓ E).toLinearMap.comp
        (rationalEllAdicCohomologyPullback ℓ θ 1) =
      ((padicCharacterPullback ℓ (ContinuousMonoidHom.ofClass
        (ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker g⁻¹))).baseChange
          ℚ_[ℓ]).comp (rationalEllAdicH1GroupCharacterEquiv ξ ℓ E).toLinearMap := by
  intro π E hz g _moduleKernel
  have h := ellAdicH1GroupCharacter_sourcePullback k L X f ξ ℓ e θ hθ hpoint
  apply TensorProduct.AlgebraTensorModule.ext
  intro c a
  change (c ⊗ₜ[ℤ_[ℓ]] ellAdicH1GroupCharacterEquiv ξ ℓ E (ellAdicCohomologyPullback ℓ θ 1 a)) =
    c ⊗ₜ[ℤ_[ℓ]] (padicCharacterPullback ℓ (ContinuousMonoidHom.ofClass
      (ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker g⁻¹))
        (ellAdicH1GroupCharacterEquiv ξ ℓ E a))
  exact congrArg (fun χ => c ⊗ₜ[ℤ_[ℓ]] χ) (LinearMap.congr_fun h a)

end SourceAction

section ConstantField

variable (k L : Type uGeom) [Field k] [Field L] [Algebra k L] [IsSepClosure k L]
  (X : Scheme.{uGeom}) [CompactSpace X] [QuasiSeparatedSpace X] [X.Over (Spec (.of k))]

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k L))
local notation "f" => (X ↘ Spec (CommRingCat.of k))

variable [ConnectedSpace ↑(Limits.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap k L))) (X ↘ Spec (.of k)))]
  {Ω : Type uGeom} [Field Ω] [IsSepClosed Ω]
  (ξ : Spec (.of Ω) ⟶ Limits.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap k L))) (X ↘ Spec (.of k)))
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- Actual rational H¹ in the trace presentation expressed as characters of
the original arithmetic kernel. Pullback symmetry is an explicit scheme map. -/
def rationalConstantFieldKernelCharacterEquiv :
    let π := FiniteEtale.arithmeticFundamentalGroupHom k L f (ξ ≫ Limits.pullback.snd b f)
    let _characterModule :
      Module ℤ_[ℓ] (Additive (π.toMonoidHom.ker →ₜ* Multiplicative ℤ_[ℓ])) :=
        padicCharacterModule ℓ π.toMonoidHom.ker
    rationalEllAdicCohomology ℓ (Limits.pullback f b) 1 ≃ₗ[ℚ_[ℓ]]
      TensorProduct ℤ_[ℓ] ℚ_[ℓ]
        (Additive (π.toMonoidHom.ker →ₜ* Multiplicative ℤ_[ℓ])) := by
  intro π _characterModule
  let s := Limits.pullbackSymmetry b f
  let : ConnectedSpace ↑(Limits.pullback f b) :=
    s.hom.homeomorph.connectedSpace_iff.mp inferInstance
  exact (rationalEllAdicH1Iso ξ ℓ s).trans
    (rationalEllAdicH1GroupCharacterEquiv ξ ℓ
      (FiniteEtale.geometricFundamentalGroupKernelEquiv k L X f ξ))

/-- The comparison uses the original pullback along symmetry before the
original geometric-kernel character comparison. -/
theorem rationalConstantFieldKernelCharacterEquiv_apply
    (a : rationalEllAdicCohomology ℓ (Limits.pullback f b) 1) :
    rationalConstantFieldKernelCharacterEquiv k L X ξ ℓ a =
      rationalEllAdicH1GroupCharacterEquiv ξ ℓ
        (FiniteEtale.geometricFundamentalGroupKernelEquiv k L X f ξ)
          (rationalEllAdicCohomologyPullback ℓ (Limits.pullbackSymmetry b f).hom 1 a) := rfl

end ConstantField

section Frobenius

variable (k L F Ω : Type uGeom) [Field k] [Fintype k] [Field L] [Field F] [Field Ω]
  [Algebra k L] [IsSepClosure k L]
  [Algebra k F] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
  [Algebra L Ω] [IsScalarTower k L Ω]
  [IsSepClosure F Ω] [IsSepClosed Ω]
  (X : Scheme.{uGeom}) [IsIntegral X] [IsNormalIntegral X]
  [CompactSpace X] [QuasiSeparatedSpace X] [X.Over (Spec (.of k))]

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k L))
local notation "f" => (X ↘ Spec (CommRingCat.of k))

variable [ConnectedSpace ↑(Limits.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap k L))) (X ↘ Spec (.of k)))]
  (j : Spec (.of F) ⟶ X) [IsPreimmersion j] [IsDominant j] [QuasiCompact j]
  (x : Spec (.of Ω) ⟶ Limits.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap k L))) (X ↘ Spec (.of k)))
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- The actual trace Frobenius is conjugation by an internally constructed
positive arithmetic Frobenius lift on characters of the original geometric
kernel. Generic-point and coefficient projections are retained explicitly. -/
theorem exists_arithmeticFrobenius_characterComparison
    (hX : x ≫ Limits.pullback.snd b f =
      Spec.map (CommRingCat.ofHom (algebraMap F Ω)) ≫ j)
    (hL : x ≫ Limits.pullback.fst b f =
      Spec.map (CommRingCat.ofHom (algebraMap L Ω))) :
    let π := FiniteEtale.arithmeticFundamentalGroupHom k L f (x ≫ Limits.pullback.snd b f)
    let _moduleKernel := padicCharacterModule ℓ π.toMonoidHom.ker
    ∃ g : Aut (FiniteEtale.fiber (x ≫ Limits.pullback.snd b f)),
      π g = FiniteField.frobeniusAlgEquivOfAlgebraic k L ∧
      ∀ a : rationalEllAdicCohomology ℓ (Limits.pullback f b) 1,
        rationalConstantFieldKernelCharacterEquiv k L X x ℓ
            (finiteFieldFrobeniusRationalEllAdicCohomology k L X ℓ 1 a) =
          ((padicCharacterPullback ℓ (ContinuousMonoidHom.ofClass
            (ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker g))).baseChange
              ℚ_[ℓ]) (rationalConstantFieldKernelCharacterEquiv k L X x ℓ a) := by
  intro π _moduleKernel
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic k L
  let s := Limits.pullbackSymmetry b f
  let : ConnectedSpace ↑(Limits.pullback f b) :=
    s.hom.homeomorph.connectedSpace_iff.mp inferInstance
  have hbase : (x ≫ Limits.pullback.snd b f) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by
    rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc, hL]
    exact FiniteEtale.fieldGeometricPoint_comp k L Ω
  have hgeneric : (Spec.map (CommRingCat.ofHom (algebraMap F Ω)) ≫ j) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by
    rw [← hX]
    exact hbase
  obtain ⟨ρ, hρ⟩ := FiniteEtale.exists_inverseFrobeniusFieldSource k L F Ω f j hgeneric
  let e := Scheme.Spec.mapIso ρ.toRingEquiv.toCommRingCatIso.op
  let θ₀ := Scheme.constantFieldTwist k L X φ.symm
  let θ := s.hom ≫ θ₀ ≫ s.inv
  have hθX : θ ≫ Limits.pullback.snd b f = Limits.pullback.snd b f := by
    simp only [θ, θ₀, s, Category.assoc, Limits.pullbackSymmetry_inv_comp_snd,
      Scheme.constantFieldTwist_fst, Limits.pullbackSymmetry_hom_comp_fst]
  have hθL : θ ≫ Limits.pullback.fst b f = Limits.pullback.fst b f ≫
      Spec.map (CommRingCat.ofHom φ.symm.toRingHom) := by
    simp only [θ, θ₀, s, Category.assoc, Limits.pullbackSymmetry_inv_comp_fst,
      Scheme.constantFieldTwist_snd, Limits.pullbackSymmetry_hom_comp_snd_assoc]
  have hs : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap F Ω)) =
      Spec.map (CommRingCat.ofHom (algebraMap F Ω)) := by
    change Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap F Ω)) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    ext a
    exact ρ.commutes a
  have hcoeff : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap L Ω)) =
      Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫
        Spec.map (CommRingCat.ofHom φ.symm.toRingHom) := by
    change Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap L Ω)) = _
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp]
    exact congrArg (fun r : L →+* Ω => Spec.map (CommRingCat.ofHom r)) hρ
  have hpoint : e.hom ≫ x = x ≫ θ := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, hL, hcoeff, Category.assoc, hθL, ← Category.assoc, hL]
    · rw [Category.assoc, hX, ← Category.assoc, hs, Category.assoc, hθX, hX]
  let hz : e.hom ≫ (x ≫ Limits.pullback.snd b f) = x ≫ Limits.pullback.snd b f := by
    rw [← Category.assoc, hpoint, Category.assoc, hθX]
  let g₀ : Aut (FiniteEtale.fiber (x ≫ Limits.pullback.snd b f)) :=
    ⟨FiniteEtale.fiberSourceIso (x ≫ Limits.pullback.snd b f) e ≪≫
      eqToIso (congrArg FiniteEtale.fiber hz)⟩
  obtain ⟨α, hα⟩ := FiniteEtale.arithmeticFundamentalGroupHom_sourceAction
    k L Ω f (x ≫ Limits.pullback.snd b f) hbase
  have hlabel : π g₀ = α * φ.symm * α⁻¹ := hα e ρ.toRingHom rfl φ.symm hρ hz
  have hc : Commute α φ := by
    change α * φ = φ * α
    apply AlgEquiv.ext
    intro a
    change α (a ^ Fintype.card k) = (α a) ^ Fintype.card k
    exact map_pow α a (Fintype.card k)
  have hg₀ : π g₀ = φ.symm := hlabel.trans (by
    change α * φ⁻¹ * α⁻¹ = φ⁻¹
    rw [hc.inv_right.eq, mul_assoc, mul_inv_cancel, mul_one])
  refine ⟨g₀⁻¹, ?_, ?_⟩
  · rw [map_inv, hg₀]
    exact inv_inv φ
  · intro a
    have hcom : θ ≫ s.hom = s.hom ≫ θ₀ := by
      simp only [θ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hsq := rationalEllAdicH1Pullback_square x ℓ s.hom θ θ₀ hcom
    have hact := rationalEllAdicH1GroupCharacter_sourcePullback
      k L X f x ℓ e θ hθX hpoint
    rw [rationalConstantFieldKernelCharacterEquiv_apply,
      rationalConstantFieldKernelCharacterEquiv_apply,
      finiteFieldFrobeniusRationalEllAdicCohomology_eq_inverseArithmetic]
    exact (congrArg (rationalEllAdicH1GroupCharacterEquiv x ℓ
      (FiniteEtale.geometricFundamentalGroupKernelEquiv k L X f x))
        (LinearMap.congr_fun hsq a).symm).trans
          (LinearMap.congr_fun hact (rationalEllAdicCohomologyPullback ℓ s.hom 1 a))

end Frobenius

end EtaleFundamentalGroups.Cohomology
