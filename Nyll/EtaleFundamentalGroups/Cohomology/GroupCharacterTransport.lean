/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.MixedPadicCharacters
public import Nyll.EtaleCohomology.Frobenius.RationalAdic
public import Nyll.EtaleFundamentalGroups.Cohomology.LinearAdicH1Comparison
public import Nyll.EtaleFundamentalGroups.Cohomology.PointedH1Pullback
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricAbelianGaloisAction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.SourceIsoConjugation
public import Nyll.ProCGroups.Topologies.Conjugation

/-!
# Actual H¹ characters on identified geometric groups

The existing H¹ comparison is transported along an actual continuous group
equivalence, respecting the two existing pointwise module structures.
Pointed naturality is proved at every finite coefficient level. In particular,
the geometric Frobenius operator is identified with the actual inverse
arithmetic constant-field twist, with its original pointed group map.

Source-induced pointed comparisons give arithmetic conjugation on the literal
geometric kernel. This supplies the action comparison used with the geometric
group equivalence of a section-neighborhood cover.
-/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open EtaleCohomology.Classical ProCGroups.Abelian
open scoped TensorProduct

namespace EtaleFundamentalGroups.Cohomology

section GroupTransport

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω]
  (ξ : Spec (.of Ω) ⟶ X) (ℓ : ℕ) [Fact ℓ.Prime]
  {G : Type v} [Group G] [TopologicalSpace G]
  (e : Aut (FiniteEtale.fiber ξ) ≃ₜ* G)

/-- Characters of an actual geometric fundamental group expressed on an
identified topological group, with the existing pointwise scalar structures. -/
def padicCharactersGroupEquiv :
    let _characterModule : Module ℤ_[ℓ] (Additive (G →ₜ* Multiplicative ℤ_[ℓ])) :=
      padicCharacterModule ℓ G
    padicCharacters ξ ℓ ≃ₗ[ℤ_[ℓ]] Additive (G →ₜ* Multiplicative ℤ_[ℓ]) := by
  intro _characterModule
  exact
    { toFun := fun χ => Additive.ofMul
        (χ.toMul.comp (ContinuousMonoidHom.ofClass e.symm))
      invFun := fun χ => Additive.ofMul
        (χ.toMul.comp (ContinuousMonoidHom.ofClass e))
      left_inv := fun χ => ContinuousMonoidHom.ext fun g =>
        congrArg χ.toMul (e.symm_apply_apply g)
      right_inv := fun χ => ContinuousMonoidHom.ext fun g =>
        congrArg χ.toMul (e.apply_symm_apply g)
      map_add' := fun _ _ => ContinuousMonoidHom.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousMonoidHom.ext fun _ => rfl }

/-- Transport retains the value of the original character on every group element. -/
@[simp] theorem padicCharactersGroupEquiv_apply
    (χ : padicCharacters ξ ℓ) (g : G) :
    (padicCharactersGroupEquiv ξ ℓ e χ).toMul g = χ.toMul (e.symm g) := rfl

variable [ConnectedSpace X] [IsSepClosed Ω]

/-- Actual integral H¹ expressed as characters of the identified geometric group. -/
def ellAdicH1GroupCharacterEquiv :
    let _characterModule : Module ℤ_[ℓ] (Additive (G →ₜ* Multiplicative ℤ_[ℓ])) :=
      padicCharacterModule ℓ G
    ellAdicCohomology X ℓ 1 ≃ₗ[ℤ_[ℓ]] Additive (G →ₜ* Multiplicative ℤ_[ℓ]) := by
  intro _characterModule
  exact (ellAdicH1PadicCharacterLinearEquiv ξ ℓ).trans
    (padicCharactersGroupEquiv ξ ℓ e)

/-- The H¹ comparison is evaluated on the original geometric fundamental group. -/
@[simp] theorem ellAdicH1GroupCharacterEquiv_apply
    (a : ellAdicCohomology X ℓ 1) (g : G) :
    (ellAdicH1GroupCharacterEquiv ξ ℓ e a).toMul g =
      (ellAdicH1PadicCharacterLinearEquiv ξ ℓ a).toMul (e.symm g) := rfl

/-- Rational H¹ is the actual scalar extension of the same integral comparison. -/
def rationalEllAdicH1GroupCharacterEquiv :
    let _characterModule : Module ℤ_[ℓ] (Additive (G →ₜ* Multiplicative ℤ_[ℓ])) :=
      padicCharacterModule ℓ G
    rationalEllAdicCohomology ℓ X 1 ≃ₗ[ℚ_[ℓ]]
      TensorProduct ℤ_[ℓ] ℚ_[ℓ] (Additive (G →ₜ* Multiplicative ℤ_[ℓ])) := by
  intro _characterModule
  exact (ellAdicH1GroupCharacterEquiv ξ ℓ e).baseChange ℤ_[ℓ] ℚ_[ℓ] _ _

end GroupTransport

section PointedPullback

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  {Ω Ω' : Type u} [Field Ω] [Field Ω']
  (ξ : Spec (.of Ω) ⟶ X) (η : Spec (.of Ω') ⟶ Y)
  (t : FiniteEtale.pullback f ⋙ FiniteEtale.fiber ξ ≅ FiniteEtale.fiber η)
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- Integral characters pull back along the actual specified pointed group map. -/
def padicCharacterPointedPullback : padicCharacters η ℓ →ₗ[ℤ_[ℓ]] padicCharacters ξ ℓ where
  toFun χ := Additive.ofMul
    (χ.toMul.comp (autHomOfCompIso (FiniteEtale.pullback f) t))
  map_add' _ _ := ContinuousMonoidHom.ext fun _ => rfl
  map_smul' _ _ := ContinuousMonoidHom.ext fun _ => rfl

variable [ConnectedSpace X] [ConnectedSpace Y] [IsSepClosed Ω] [IsSepClosed Ω']

attribute [local instance] finiteCoefficientTopology finiteCoefficientDiscrete

/-- Pointed geometric naturality holds on the actual integral inverse limit. -/
theorem ellAdicH1Character_pointedPullback (a : ellAdicCohomology Y ℓ 1) :
    ellAdicH1PadicCharacterLinearEquiv ξ ℓ (ellAdicCohomologyPullback ℓ f 1 a) =
      padicCharacterPointedPullback f ξ η t ℓ
        (ellAdicH1PadicCharacterLinearEquiv η ℓ a) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  apply ContinuousMonoidHom.ext
  intro g
  have hv :
      ((ellAdicH1PadicCharacterEquiv ξ ℓ (ellAdicCohomologyPullback ℓ f 1 a)).toMul g).toAdd =
        ((ellAdicH1PadicCharacterEquiv η ℓ a).toMul
          (autHomOfCompIso (FiniteEtale.pullback f) t g)).toAdd := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    cases n with
    | zero =>
        have : Subsingleton (ZMod (ℓ ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero ℓ)
        exact Subsingleton.elim _ _
    | succ n =>
        rw [ellAdicH1PadicCharacterEquiv_reduction,
          ellAdicH1PadicCharacterEquiv_reduction]
        exact (congrArg (fun χ : Aut (FiniteEtale.fiber ξ) →ₜ*
          Multiplicative (ellPowerCoefficients ℓ n) => (χ g).toAdd.down)
            (h1Character_pointedSchemePullback f (ellPowerCoefficients ℓ n)
              ξ η t (a.val n))).symm
  exact congrArg Multiplicative.ofAdd hv

/-- Rational pointed naturality retains the actual tensor comparison and pullback. -/
theorem rationalEllAdicH1TensorCharacter_pointedPullback :
    (rationalEllAdicH1TensorCharacterEquiv ξ ℓ).toLinearMap.comp
        (rationalEllAdicCohomologyPullback ℓ f 1) =
      ((padicCharacterPointedPullback f ξ η t ℓ).baseChange ℚ_[ℓ]).comp
        (rationalEllAdicH1TensorCharacterEquiv η ℓ).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro c a
  change (c ⊗ₜ[ℤ_[ℓ]]
      ellAdicH1PadicCharacterLinearEquiv ξ ℓ (ellAdicCohomologyPullback ℓ f 1 a)) =
    c ⊗ₜ[ℤ_[ℓ]] (padicCharacterPointedPullback f ξ η t ℓ
      (ellAdicH1PadicCharacterLinearEquiv η ℓ a))
  exact congrArg (fun χ => c ⊗ₜ[ℤ_[ℓ]] χ)
    (ellAdicH1Character_pointedPullback f ξ η t ℓ a)

end PointedPullback

section SourceAction

/-- The specified source comparison identifies the pointed pullback group
map with its original conjugation map. This comparison applies to every
coefficient group before taking finite or adic characters. -/
theorem pointedGroupMap_sourceComparison
    {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (θ : S ⟶ S) (ξ η : Spec (.of Ω) ⟶ S) (h : ξ ≫ θ = η)
    (s : FiniteEtale.fiber ξ ≅ FiniteEtale.fiber η)
    (v : Aut (FiniteEtale.fiber ξ)) :
    autHomOfCompIso (FiniteEtale.pullback θ)
        (FiniteEtale.pullbackFiberIso θ ξ ≪≫
          eqToIso (congrArg FiniteEtale.fiber h) ≪≫ s.symm) v =
      s.symm.conjAut (FiniteEtale.pointedFundamentalGroupHom θ ξ η h v) := by
  subst η
  simp only [eqToIso_refl, Iso.refl_trans]
  change (FiniteEtale.pullbackFiberIso θ ξ ≪≫ s.symm).conjAut _ =
    s.symm.conjAut ((FiniteEtale.pullbackFiberIso θ ξ).conjAut _)
  exact Iso.trans_conjAut _ _ _

variable (k L : Type u) [Field k] [Field L] [Algebra k L] [IsSepClosure k L]
  (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
  (f : X ⟶ Spec (.of k))
  [ConnectedSpace ↑(Limits.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (ξ : Spec (.of Ω) ⟶ Limits.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)

/-- Before choosing any coefficients, the original geometric-kernel
equivalence intertwines the source-induced pointed scheme map with inverse
conjugation by the original arithmetic lift. Finite, adic, and primary
comparisons can all use this same original-group identity. -/
theorem geometricKernelEquiv_sourcePullback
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
    let s := FiniteEtale.fiberSourceIso ξ e
    let t := FiniteEtale.pullbackFiberIso θ ξ ≪≫
      eqToIso (congrArg FiniteEtale.fiber hpoint.symm) ≪≫ s.symm
    ∀ v : π.toMonoidHom.ker,
      autHomOfCompIso (FiniteEtale.pullback θ) t (E.symm v) =
        E.symm (ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker g⁻¹ v) := by
  intro π E hz g s t v
  have hi : FiniteEtale.fundamentalGroupHom (Limits.pullback.snd _ f) ξ (E.symm v) =
      v.val :=
    (FiniteEtale.geometricFundamentalGroupKernelEquiv_apply
      k L X f ξ (E.symm v)).symm.trans
        (congrArg Subtype.val (E.apply_symm_apply v))
  apply E.injective
  rw [E.apply_symm_apply]
  apply Subtype.ext
  change FiniteEtale.fundamentalGroupHom (Limits.pullback.snd _ f) ξ
      (autHomOfCompIso (FiniteEtale.pullback θ) t (E.symm v)) =
    g⁻¹ * v.val * (g⁻¹)⁻¹
  rw [pointedGroupMap_sourceComparison θ ξ (e.hom ≫ ξ) hpoint.symm s]
  exact (FiniteEtale.fundamentalGroupHom_sourceDeck_conjugate
    ξ e (Limits.pullback.snd _ f) θ hθ hpoint (E.symm v)).trans (by rw [hi, inv_inv])

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- An actual source-induced scheme action is inverse arithmetic conjugation
on integral characters of the literal geometric kernel. The conjugation
identity is derived from the original scheme maps and the source comparison. -/
theorem ellAdicH1GroupCharacter_sourcePullback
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
    (ellAdicH1GroupCharacterEquiv ξ ℓ E).toLinearMap.comp (ellAdicCohomologyPullback ℓ θ 1) =
      (padicCharacterPullback ℓ (ContinuousMonoidHom.ofClass
        (ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker g⁻¹))).comp
          (ellAdicH1GroupCharacterEquiv ξ ℓ E).toLinearMap := by
  intro π E hz g _moduleKernel
  let s := FiniteEtale.fiberSourceIso ξ e
  let t := FiniteEtale.pullbackFiberIso θ ξ ≪≫
    eqToIso (congrArg FiniteEtale.fiber hpoint.symm) ≪≫ s.symm
  let C := autHomOfCompIso (FiniteEtale.pullback θ) t
  apply LinearMap.ext
  intro a
  apply ContinuousMonoidHom.ext
  intro v
  change (ellAdicH1PadicCharacterLinearEquiv ξ ℓ (ellAdicCohomologyPullback ℓ θ 1 a)).toMul
      (E.symm v) =
    (ellAdicH1PadicCharacterLinearEquiv ξ ℓ a).toMul
      (E.symm (ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker g⁻¹ v))
  have hn := congrArg (fun χ : padicCharacters ξ ℓ => χ.toMul (E.symm v))
    (ellAdicH1Character_pointedPullback θ ξ ξ t ℓ a)
  change _ = (ellAdicH1PadicCharacterLinearEquiv ξ ℓ a).toMul (C (E.symm v)) at hn
  refine hn.trans (congrArg (ellAdicH1PadicCharacterLinearEquiv ξ ℓ a).toMul ?_)
  exact geometricKernelEquiv_sourcePullback k L X f ξ e θ hθ hpoint v

end SourceAction

end EtaleFundamentalGroups.Cohomology
