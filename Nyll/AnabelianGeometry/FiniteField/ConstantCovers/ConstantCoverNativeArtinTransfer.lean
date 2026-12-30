/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverAbelianTransfer
public import Nyll.EtaleFundamentalGroups.GaloisCovers.NativeArtinCoverTransfer
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.AbsoluteArtin
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.EmbeddedArtinTransfer
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.Extension.BaseChange

/-!
# Native reciprocity on the original selected constant cover

The actual upper source extends to the same original selected geometric
point of the constant cover. Transport along that proved point equality
therefore identifies its native source map with the original covering
group, whose transfer was constructed independently from the original
arithmetic inverse image.

The original finite-cover transfer theorem proves their exact comparison.
Consequently native Artin inclusion uses the same original transfer that
commutes with the marked constant-cover mixed map.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open ProCGroups.FiniteStepSolvableQuotients FunctionField LocalClassFieldTheory

namespace AnabelianGeometry.FiniteField.ArithmeticSection

/-- Transporting the actual source point preserves the literal pointed
covering homomorphism. -/
theorem pointedFundamentalGroupHom_transport_source
    {X Y : Scheme} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (f : Y ⟶ X) {x x' : Spec (.of Ω) ⟶ Y} (y : Spec (.of Ω) ⟶ X)
    (h : x = x') (hx : x ≫ f = y) (hx' : x' ≫ f = y) (g : π₁ᵉᵗ(x)) :
    pointedFundamentalGroupHom f x' y hx'
        (continuousConjAut (eqToIso (congrArg fiber h)) g) =
      pointedFundamentalGroupHom f x y hx g := by
  cases h
  rfl

private theorem abelianization_congr_trans_symm
    {P Q R : Type*} [Group P] [Group Q] [Group R]
    [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
    [IsTopologicalGroup P] [IsTopologicalGroup Q] [IsTopologicalGroup R]
    (e : P ≃ₜ* Q) (f : Q ≃ₜ* R) (a : TopologicalAbelianization R) :
    TopologicalAbelianization.congr e
        ((TopologicalAbelianization.congr (e.trans f)).symm a) =
      (TopologicalAbelianization.congr f).symm a := by
  obtain ⟨r, rfl⟩ := TopologicalAbelianization.surjective_mk R a
  change TopologicalAbelianization.mk Q (e (e.symm (f.symm r))) =
    TopologicalAbelianization.mk Q (f.symm r)
  rw [e.apply_symm_apply]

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
  (eK : SeparableClosure K ≃ₐ[K] Ω) (eL : SeparableClosure L ≃ₐ[L] Ω)

/-- The native upper source map at the same original selected point of
the actual constant cover. The only transport is its proved point equality. -/
def constantCoverSourceNativeAbelianHom :
    localAbsoluteAbelianProfinite L →ₜ* TopologicalAbelianization π₁ᵉᵗ(y) :=
  (ContinuousMonoidHom.ofClass
    (TopologicalAbelianization.congr (continuousConjAut
      (eqToIso (congrArg fiber hq))))).comp
        (nativeSourceAbelianHomOfClosure q eL)

omit [Finite k] in
/-- Original native transfer into the actual upper field gives the same
original transfer into the selected constant-cover group. All fields,
point maps, and arithmetic inverse images are the original ones. -/
theorem constantCoverSourceNativeAbelian_transfer
    (a : localAbsoluteAbelianProfinite K) :
    constantCoverSourceNativeAbelianHom k κ E f K L Ω p q hq eL
        (nativeAbsoluteTransferOfEmbedding K L (coverSourceNativeEmbedding K L Ω eK) a) =
      constantCoverOriginalTransfer k κ E f x G hfix
        (nativeSourceAbelianHomOfClosure p eK a) := by
  have hMfinite : Finite (π₁ᵉᵗ(x) ⧸ (arithmeticPreimageCover π G).toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen (arithmeticPreimageCover π G).toSubgroup
      (arithmeticPreimageCover π G).isOpen'
  let C := continuousConjAut (eqToIso (congrArg fiber hq))
  let T := constantCoverGroupEquivArithmeticPreimage k κ E f x G.toOpenSubgroup hfix
  let eW := C.trans T
  have hpoint : (ξ L Ω ≫ q) ≫ (W).hom = x :=
    (congrArg (fun z => z ≫ (W).hom) hq).trans
      (arithmeticConstantFieldLift_comp k E κ f x)
  have heW (g : π₁ᵉᵗ(ξ L Ω ≫ q)) :
      (eW g).val = pointedFundamentalGroupHom (W).hom (ξ L Ω ≫ q) x hpoint g :=
    (constantCoverGroupEquivArithmeticPreimage_coe k κ E f x G.toOpenSubgroup hfix (C g)).trans
      (pointedFundamentalGroupHom_transport_source (W).hom x hq hpoint
        (arithmeticConstantFieldLift_comp k E κ f x) g)
  have ht := nativeAbsoluteTransfer_coverSource K L Ω eK W p q hpoint
    (arithmeticPreimageCover π G) eW heW eL a
  have h := congrArg (TopologicalAbelianization.congr C) ht
  exact h.trans (abelianization_congr_trans_symm C T
    (openNormalTransferTopologicalAbelianization (arithmeticPreimageCover π G)
      (nativeSourceAbelianHomOfClosure p eK a)))

section Artin

variable (k₀ : Type) [Field k₀] [Finite k₀]
  [Algebra k₀ K] [Algebra k₀ L] [IsScalarTower k₀ K L]
  [Algebra (RatFunc k₀) K] [IsScalarTower k₀ (RatFunc k₀) K] [FunctionField k₀ K]
  [Algebra (RatFunc k₀) L] [IsScalarTower k₀ (RatFunc k₀) L] [FunctionField k₀ L]
  [AlgebraicCurve.HasPrincipalDivisors k₀ K] [AlgebraicCurve.HasPrincipalDivisors k₀ L]

omit [Finite k] in
/-- Native Artin inclusion is the original selected constant-cover
transfer. The coefficient field for CFT may be smaller than the actual
finite arithmetic base of the covering curve. -/
theorem constantCoverSourceNativeAbelian_artin_baseChange
    (c : FunctionField.IdeleClassGroup k₀ K) :
    constantCoverSourceNativeAbelianHom k κ E f K L Ω p q hq eL
        (FunctionField.absoluteArtin k₀ L
          (FunctionField.IdeleClassGroup.baseChange (k := k₀) (K := K) (L := L) c)) =
      constantCoverOriginalTransfer k κ E f x G hfix
        (nativeSourceAbelianHomOfClosure p eK (FunctionField.absoluteArtin k₀ K c)) := by
  rw [FunctionField.absoluteArtin_baseChange_transferOfEmbedding K L
    (coverSourceNativeEmbedding K L Ω eK) k₀]
  exact constantCoverSourceNativeAbelian_transfer k κ E f K L Ω p q hq G hfix eK eL
    (FunctionField.absoluteArtin k₀ K c)

end Artin

end AnabelianGeometry.FiniteField.ArithmeticSection
