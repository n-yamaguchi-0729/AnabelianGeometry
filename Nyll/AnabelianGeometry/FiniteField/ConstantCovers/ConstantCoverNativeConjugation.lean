/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverNativeArtinTransfer
public import Nyll.EtaleFundamentalGroups.GaloisCovers.NativeCoverConjugation
public import Nyll.ProCGroups.Abelian.FirstCoverConjugationCovariance
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ProCGroups.Topologies.Conjugation
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso
public import Mathlib.FieldTheory.KrullTopology

/-!
# The original marked constant-cover map retains the native deck action

The selected constant-cover group is the actual arithmetic inverse image.
Its deck operator is original ambient conjugation through that exact
identification. The native absolute action supplied by an original field
automorphism gives this same deck operator on every original abelian
representative.

The marked constant-cover isomorphism extracted from the same original
mixed isomorphism intertwines these operators for independently chosen
ambient lifts with the same original arithmetic label. This gives the
conjugation covariance required for descent through good constant stages.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open ProCGroups.FiniteStepSolvableQuotients KummerTheory

namespace AnabelianGeometry.FiniteField.ArithmeticSection

section OriginalCover

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ)
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X : Scheme} [ConnectedSpace X] (f : X ⟶ Spec (.of k))
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
  (G : OpenNormalSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)

local notation "π" => arithmeticFundamentalGroupHom k κ f xi
local notation "y" => arithmeticConstantFieldLift k E κ f xi
local notation "H" => OpenSubgroup.toSubgroup
  (OpenNormalSubgroup.toOpenSubgroup (arithmeticPreimageCover π G))
local notation "T" => constantCoverGroupEquivArithmeticPreimage
  k κ E f xi (OpenNormalSubgroup.toOpenSubgroup G) hfix

/-- Original ambient conjugation on the selected actual constant cover. -/
def constantCoverOriginalConjugation (g : π₁ᵉᵗ(xi)) : π₁ᵉᵗ(y) ≃ₜ* π₁ᵉᵗ(y) :=
  (T).trans ((ProCGroups.Subgroup.conjNormalContinuousMulEquiv H g).trans (T).symm)

omit [Finite k] in
/-- The selected-cover operator is original subgroup conjugation on the
same original topological abelian representatives. -/
theorem constantCoverOriginalConjugation_abelian
    (g : π₁ᵉᵗ(xi)) (z : TopologicalAbelianization π₁ᵉᵗ(y)) :
    TopologicalAbelianization.congr T
        (TopologicalAbelianization.congr
          (constantCoverOriginalConjugation k κ E f xi G hfix g) z) =
      TopologicalAbelianization.congr (ProCGroups.Subgroup.conjNormalContinuousMulEquiv H g)
        (TopologicalAbelianization.congr T z) := by
  obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk π₁ᵉᵗ(y) z
  exact congrArg (TopologicalAbelianization.mk H)
    ((T).apply_symm_apply (ProCGroups.Subgroup.conjNormalContinuousMulEquiv H g (T x)))

end OriginalCover

section NativeCover

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ)
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X : Scheme} [IsIntegral X] [IsNormalIntegral X]
  (f : X ⟶ Spec (.of k))
  (K L Ω : Type) [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  [FiniteDimensional K L] [IsGalois K L]
  [IsSepClosure K Ω] [IsSepClosure L Ω] [IsSepClosed Ω]
  (p : Spec (.of K) ⟶ X) [IsDominant p] [IsPreimmersion p]

local notation "W" => CategoryTheory.Functor.obj (pullback f) (originalConstantFieldCover k E)
local notation "x" => ξ K Ω ≫ p
local notation "y" => arithmeticConstantFieldLift k E κ f x
local notation "π" => arithmeticFundamentalGroupHom k κ f x

variable
  [IsIntegral
    (CategoryTheory.Functor.obj (pullback f) (originalConstantFieldCover k E)).left]
  [IsNormalIntegral
    (CategoryTheory.Functor.obj (pullback f) (originalConstantFieldCover k E)).left]
  (q : Spec (.of L) ⟶
    (CategoryTheory.Functor.obj (pullback f) (originalConstantFieldCover k E)).left)
  [IsDominant q] [IsPreimmersion q]
  (hq : ξ L Ω ≫ q = arithmeticConstantFieldLift k E κ f (ξ K Ω ≫ p))
  (G : OpenNormalSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (eL : SeparableClosure L ≃ₐ[L] Ω)
  (σ : Gal(Ω/K))

local notation "τL" => AlgEquiv.toRingEquiv (AlgEquiv.restrictNormal σ L)
local notation "hσ" => fun a : L => Eq.symm (AlgEquiv.restrictNormal_commutes σ L a)
local notation "δAb" => nativeSemilinearAbsoluteAbelianEquiv eL τL (AlgEquiv.toRingEquiv σ) hσ
local notation "g" => fieldSourceAbsoluteGaloisHom K Ω p σ

omit [Finite k] [IsNormalIntegral X] [FiniteDimensional K L]
  [IsDominant p] [IsPreimmersion p]
  [IsNormalIntegral
    (CategoryTheory.Functor.obj (pullback f) (originalConstantFieldCover k E)).left]
  [IsDominant q] [IsPreimmersion q] in
/-- The original native semilinear action gives the same original deck
action at the selected constant-cover point. The comparison retains each
actual native absolute-abelian representative. -/
theorem constantCoverSourceNativeAbelian_conjugation
    (a : TopologicalAbelianization Gal(SeparableClosure L/L)) :
    constantCoverSourceNativeAbelianHom k κ E f K L Ω p q hq eL (δAb a) =
      TopologicalAbelianization.congr
        (constantCoverOriginalConjugation k κ E f x G hfix g)
        (constantCoverSourceNativeAbelianHom k κ E f K L Ω p q hq eL a) := by
  let C := continuousConjAut (eqToIso (congrArg fiber hq))
  let T := constantCoverGroupEquivArithmeticPreimage
    k κ E f x (OpenNormalSubgroup.toOpenSubgroup G) hfix
  let eW := C.trans T
  have hpoint : (ξ L Ω ≫ q) ≫ (W).hom = x :=
    (congrArg (fun z => z ≫ (W).hom) hq).trans
      (arithmeticConstantFieldLift_comp k E κ f x)
  have htransport (b : π₁ᵉᵗ(ξ L Ω ≫ q)) :
      pointedFundamentalGroupHom (W).hom y x
          (arithmeticConstantFieldLift_comp k E κ f x) (C b) =
        pointedFundamentalGroupHom (W).hom (ξ L Ω ≫ q) x hpoint b :=
    pointedFundamentalGroupHom_transport_source (W).hom x hq hpoint
      (arithmeticConstantFieldLift_comp k E κ f x) b
  have heW (b : π₁ᵉᵗ(ξ L Ω ≫ q)) :
      (eW b).val = pointedFundamentalGroupHom (W).hom (ξ L Ω ≫ q) x hpoint b :=
    (constantCoverGroupEquivArithmeticPreimage_coe
      k κ E f x (OpenNormalSubgroup.toOpenSubgroup G) hfix (C b)).trans
      (htransport b)
  apply (TopologicalAbelianization.congr T).injective
  rw [constantCoverOriginalConjugation_abelian]
  obtain ⟨ρ, rfl⟩ := TopologicalAbelianization.surjective_mk Gal(SeparableClosure L/L) a
  change TopologicalAbelianization.mk (arithmeticPreimageCover π G).toSubgroup
      (eW (nativeSourceGaloisHomOfClosure q eL
        (nativeSemilinearGaloisEquiv eL τL (AlgEquiv.toRingEquiv σ) hσ ρ))) =
    TopologicalAbelianization.mk (arithmeticPreimageCover π G).toSubgroup
      (MulAut.conjNormal g (eW (nativeSourceGaloisHomOfClosure q eL ρ)))
  exact congrArg (TopologicalAbelianization.mk (arithmeticPreimageCover π G).toSubgroup)
    (nativeSourceGaloisHom_cover_conjugation K L Ω W p q hpoint
      (arithmeticPreimageCover π G) eW heW eL σ ρ)

end NativeCover

section MarkedCovers

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X₁ X₂ : Scheme} [ConnectedSpace X₁] [ConnectedSpace X₂]
  (f₁ : X₁ ⟶ Spec (.of k)) (f₂ : X₂ ⟶ Spec (.of k))
  {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  (xi₁ : Spec (.of Ω₁) ⟶ X₁) (xi₂ : Spec (.of Ω₂) ⟶ X₂)
  (G : OpenNormalSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : (OpenNormalSubgroup.toOpenSubgroup G) ≃ₜ* Gal(κ/E))
  (ha : ∀ (σ : (OpenNormalSubgroup.toOpenSubgroup G)) (x : κ), a σ x = (σ : Gal(κ/k)) x)
  (sigma : Set ℕ)

local notation "π₁" => arithmeticFundamentalGroupHom k κ f₁ xi₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ f₂ xi₂
local notation "y₁" => arithmeticConstantFieldLift k E κ f₁ xi₁
local notation "y₂" => arithmeticConstantFieldLift k E κ f₂ xi₂
local notation "πE₁" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.algebraMap k E) f₁) y₁
local notation "πE₂" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.algebraMap k E) f₂) y₂
local notation "T₁" => constantCoverGroupEquivArithmeticPreimage
  k κ E f₁ xi₁ (OpenNormalSubgroup.toOpenSubgroup G) hfix
local notation "T₂" => constantCoverGroupEquivArithmeticPreimage
  k κ E f₂ xi₂ (OpenNormalSubgroup.toOpenSubgroup G) hfix

variable
  (e : ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ f₁ xi₁).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ f₂ xi₂).toMonoidHom.ker)
  (he : ∀ z,
    arithmeticProjection sigma (arithmeticFundamentalGroupHom k κ f₂ xi₂) (e z) =
      arithmeticProjection sigma (arithmeticFundamentalGroupHom k κ f₁ xi₁) z)

local notation "eE" => constantCoverMarkedEquiv
  k κ E f₁ f₂ xi₁ xi₂ (OpenNormalSubgroup.toOpenSubgroup G) hfix a ha sigma e he
local notation "heE" => constantCoverMarkedEquiv_over_base
  k κ E f₁ f₂ xi₁ xi₂ (OpenNormalSubgroup.toOpenSubgroup G) hfix a ha sigma e he

/-- The actual marked map on the actual constant covers intertwines
original deck conjugation for arbitrary lifts with the same original
arithmetic label. This uses the same mixed isomorphism as transfer and
closed-point reconstruction. -/
theorem constantCoverMarkedAbelian_conjugation
    (g₁ : π₁ᵉᵗ(xi₁)) (g₂ : π₁ᵉᵗ(xi₂)) (hlabel : π₂ g₂ = π₁ g₁)
    (z : TopologicalAbelianization π₁ᵉᵗ(y₁)) :
    let _ : T1Space Gal(κ/E) := @T2Space.t1Space _ (krullTopology E κ)
      (krullTopology_t2 (K := E) (L := κ))
    let compact₁ : CompactSpace (πE₁).toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πE₁
    let compact₂ : CompactSpace (πE₂).toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πE₂
    let marked : TopologicalAbelianization π₁ᵉᵗ(y₁) ≃ₜ*
        TopologicalAbelianization π₁ᵉᵗ(y₂) :=
      @arithmeticAbelianEquivOfMarked π₁ᵉᵗ(y₁) π₁ᵉᵗ(y₂)
        _ _ _ _ _ _ _ _ _ _ Gal(κ/E) _ _ sigma πE₁ πE₂ compact₁ compact₂ eE heE
    let deck₁ : π₁ᵉᵗ(y₁) ≃ₜ* π₁ᵉᵗ(y₁) :=
      constantCoverOriginalConjugation k κ E f₁ xi₁ G hfix g₁
    let deck₂ : π₁ᵉᵗ(y₂) ≃ₜ* π₁ᵉᵗ(y₂) :=
      constantCoverOriginalConjugation k κ E f₂ xi₂ G hfix g₂
    marked (TopologicalAbelianization.congr deck₁ z) =
      TopologicalAbelianization.congr deck₂ (marked z) := by
  intro _t1 _compact₁ _compact₂ marked deck₁ deck₂
  apply (TopologicalAbelianization.congr T₂).injective
  have hcomparison := constantCoverMarkedAbelian_comparison
    k κ E f₁ f₂ xi₁ xi₂ G hfix a ha sigma e he
  have hleft := congrArg
    (arithmeticPreimageCoverAbelianEquivOfFirst π₁ π₂
      (firstEquivOfMarked sigma π₁ π₂ e he)
      (firstEquivOfMarked_over_base sigma π₁ π₂ e he) G)
    (constantCoverOriginalConjugation_abelian k κ E f₁ xi₁ G hfix g₁ z)
  have hmiddle := arithmeticPreimageCoverAbelianEquivOfFirst_conjugation π₁ π₂
    (firstEquivOfMarked sigma π₁ π₂ e he)
    (firstEquivOfMarked_over_base sigma π₁ π₂ e he) G g₁ g₂ hlabel
      (TopologicalAbelianization.congr T₁ z)
  have hright := congrArg
    (TopologicalAbelianization.congr
      (ProCGroups.Subgroup.conjNormalContinuousMulEquiv
        (arithmeticPreimageCover π₂ G).toSubgroup g₂))
    (hcomparison z)
  exact (hcomparison (TopologicalAbelianization.congr deck₁ z)).trans
    (hleft.trans (hmiddle.trans (hright.symm.trans
      (constantCoverOriginalConjugation_abelian k κ E f₂ xi₂ G hfix g₂ (marked z)).symm)))

end MarkedCovers

end AnabelianGeometry.FiniteField.ArithmeticSection
