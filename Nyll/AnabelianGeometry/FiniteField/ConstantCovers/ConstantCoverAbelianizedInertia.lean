/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverInertiaFixedDescent
public import Nyll.AnabelianGeometry.FiniteField.PointSections.ArithmeticAbelianizationDisplacement
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.GaloisCohomology.FieldTheory.FiniteFrobeniusTower

/-!
# The original inertia recovered from constant-cover abelianization

The actual finite constant inclusion is onto the entire geometric kernel,
and it sends the same point's full inertia intersection onto the original
one. Consequently the inverse image of abelianized inertia on that cover,
returned through its actual inclusion, is the original inertia plus the
displacement of the original enlarged Frobenius lift.

The Frobenius lift on the cover is constructed from the original lift to
the exact power given by the constant degree. All maps retain the original
arithmetic labels and normalization points.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups.Abelian
open scoped IsMulCommutative

namespace AnabelianGeometry.FiniteField.ArithmeticSection

attribute [local instance] genericCompositeQuasiCompact genericCompositeQuasiSeparated

variable (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C U : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : C ⟶ Spec (.of k)) [GeometricallyConnected c]
  (j : U ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : G ≃ₜ* Gal(κ/E))
  (ha : ∀ (σ : G) (x : κ), a σ x = (σ : Gal(κ/k)) x)

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "W" => CategoryTheory.Functor.obj (pullback (j ≫ c))
  (originalConstantFieldCover k E)
local notation "fE" => Limits.pullback.fst
  (CategoryTheory.Comma.hom (CategoryTheory.MorphismProperty.Comma.toComma
    (originalConstantFieldCover k E))) (j ≫ c)
local notation "jE" => constantBaseChangeOpen k E c j

omit [IsIntegral C] [IsNormalIntegral C] [IsSepClosure U.functionField Ω]
  [GeometricallyConnected c] [IsOpenImmersion j] in
/-- The original constant inclusion has full geometric image. -/
theorem constantCoverFirst_geometricKernel_map :
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
    let ι := (arithmeticPreimage (arithmeticFirstProjection π) G).toSubgroup.subtype.comp
      φ.toMonoidHom
    (arithmeticFirstProjection πE).toMonoidHom.ker.map ι =
      (arithmeticFirstProjection π).toMonoidHom.ker := by
  intro instLΩ πE φ ι
  let e := constantCoverFirstGeometricEquiv k κ Ω c j E G hfix a ha
  have he (x : (arithmeticFirstProjection πE).toMonoidHom.ker) :
      (e x).val = ι x.val :=
    constantCoverFirstGeometricEquiv_coe k κ Ω c j E G hfix a ha x
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h := (e ⟨y, hy⟩).property
    rw [he] at h
    exact h
  · intro hx
    obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
    exact ⟨y.val, y.property, (he y).symm.trans (congrArg Subtype.val hy)⟩

omit [IsIntegral C] [IsNormalIntegral C] [GeometricallyConnected c] in
/-- The original constant inclusion sends the full inertia intersection at
the same absolute normalization point onto the original full intersection. -/
theorem constantCoverFirst_inertia_map
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization) :
    let _ : CategoryTheory.PreGaloisCategory.IsConnected W :=
      constantCover_isConnected k E (j ≫ c)
    let _ : IsIntegral (W).left := isIntegral_left_of_isConnected_finiteEtale W
    let _ : IsNormalIntegral (W).left := isNormalIntegral_left_of_isConnected_finiteEtale W
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
    let ι := (arithmeticPreimage (arithmeticFirstProjection π) G).toSubgroup.subtype.comp
      φ.toMonoidHom
    let actionE := firstCoverNormalizationPointAction (U := (W).left) jE Ω πE
    let DE := @MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
      (FirstCoverNormalizationPoint (U := (W).left) jE Ω πE) inferInstance actionE
      (firstCoverNormalizationPointMk (U := (W).left) jE Ω πE
        ((constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom z))
    let D := MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
      (firstCoverNormalizationPointMk j Ω π z)
    (DE ⊓ (arithmeticFirstProjection πE).toMonoidHom.ker).map ι =
      D ⊓ (arithmeticFirstProjection π).toMonoidHom.ker := by
  intro instConnected instIntegral instNormal instFL instLΩ towerFLΩ instSep πE φ ι
    actionE DE D
  have hD : DE = D.comap ι :=
    constantCoverFirstNormalizationPoint_stabilizer k κ Ω c j E G hfix a ha z
  have hA : (arithmeticFirstProjection πE).toMonoidHom.ker.map ι =
      (arithmeticFirstProjection π).toMonoidHom.ker :=
    constantCoverFirst_geometricKernel_map k κ Ω c j E G hfix a ha
  have hDmem (y : ArithmeticFirstQuotient πE.toMonoidHom.ker) :
      (y ∈ DE) = (ι y ∈ D) :=
    congrArg (fun H : Subgroup (ArithmeticFirstQuotient πE.toMonoidHom.ker) => y ∈ H) hD
  have hAmem (x : ArithmeticFirstQuotient (π).toMonoidHom.ker) :
      (x ∈ (arithmeticFirstProjection πE).toMonoidHom.ker.map ι) =
        (x ∈ (arithmeticFirstProjection π).toMonoidHom.ker) :=
    congrArg (fun H : Subgroup (ArithmeticFirstQuotient (π).toMonoidHom.ker) => x ∈ H) hA
  ext x
  constructor
  · rintro ⟨y, ⟨hyD, hyA⟩, rfl⟩
    exact ⟨(hDmem y).mp hyD, (hAmem (ι y)).mp ⟨y, hyA, rfl⟩⟩
  · rintro ⟨hxD, hxA⟩
    obtain ⟨y, hyA, rfl⟩ := (hAmem x).mpr hxA
    exact ⟨y, ⟨(hDmem y).mpr hxD, hyA⟩, rfl⟩

omit [IsIntegral C] [IsNormalIntegral C] [GeometricallyConnected c] in
/-- The actual abelianized full inertia on the constant cover, pulled back
to its geometric kernel and returned to the original group, is exactly the
original full inertia plus the enlarged Frobenius displacement. -/
theorem constantCoverFirst_abelianizedInertia_preimage
    [Fintype E] [IsAlgClosed κ]
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization) :
    let _ : CategoryTheory.PreGaloisCategory.IsConnected W :=
      constantCover_isConnected k E (j ≫ c)
    let _ : IsIntegral (W).left := isIntegral_left_of_isConnected_finiteEtale W
    let _ : IsNormalIntegral (W).left := isNormalIntegral_left_of_isConnected_finiteEtale W
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let _ : T1Space Gal(κ/E) := @T2Space.t1Space _ (krullTopology E κ)
      (krullTopology_t2 (K := E) (L := κ))
    let _ : CompactSpace πE.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πE
    let PE := ArithmeticFirstQuotient πE.toMonoidHom.ker
    let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
    let ι := (arithmeticPreimage (arithmeticFirstProjection π) G).toSubgroup.subtype.comp
      φ.toMonoidHom
    let AE := (arithmeticFirstProjection πE).toMonoidHom.ker
    let A := (arithmeticFirstProjection π).toMonoidHom.ker
    let actionE := firstCoverNormalizationPointAction (U := (W).left) jE Ω πE
    let DE := @MulAction.stabilizer PE
      (FirstCoverNormalizationPoint (U := (W).left) jE Ω πE) inferInstance actionE
      (firstCoverNormalizationPointMk (U := (W).left) jE Ω πE
        ((constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom z))
    let D := MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
      (firstCoverNormalizationPointMk j Ω π z)
    ∀ δ : PE, arithmeticFirstProjection πE δ =
      FiniteField.frobeniusAlgEquivOfAlgebraic E κ →
      ((((DE ⊓ AE).map (TopologicalAbelianization.mk PE)).comap
        ((TopologicalAbelianization.mk PE).comp AE.subtype)).map AE.subtype).map ι =
        (D ⊓ A) ⊔ conjugationDifferenceImage A (ι δ) := by
  intro instConnected instIntegral instNormal instFL instLΩ towerFLΩ instSep πE
    t1Galois kernelCompact PE φ ι AE A actionE DE D δ hδ
  have : TotallyDisconnectedSpace PE :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (arithmeticFirstKernel πE.toMonoidHom.ker) (arithmeticFirstKernel_isClosed πE.toMonoidHom.ker)
  have hA : AE.map ι = A :=
    constantCoverFirst_geometricKernel_map k κ Ω c j E G hfix a ha
  have hpre := finiteField_abelianized_geometricSubgroup_preimage E κ
    (arithmeticFirstProjection πE) δ hδ (DE ⊓ AE) inf_le_right
  have hmapped := congrArg (fun H : Subgroup PE => H.map ι) hpre
  have hI : (DE ⊓ AE).map ι = D ⊓ A :=
    constantCoverFirst_inertia_map k κ Ω c j E G hfix a ha z
  have hdisplacement : (conjugationDifferenceImage AE δ).map ι =
      conjugationDifferenceImage A (ι δ) :=
    conjugationDifferenceImage_map_of_hom AE A ι hA δ
  exact hmapped.trans
    ((Subgroup.map_sup (DE ⊓ AE) (conjugationDifferenceImage AE δ) ι).trans
      (congrArg₂ (fun I J : Subgroup (ArithmeticFirstQuotient (π).toMonoidHom.ker) => I ⊔ J)
        hI hdisplacement))

omit [IsIntegral C] [IsNormalIntegral C] [IsSepClosure U.functionField Ω]
  [GeometricallyConnected c] [IsOpenImmersion j] in
/-- The exact constant-degree power of any original Frobenius lift is an
actual Frobenius lift on the same finite constant cover. -/
theorem exists_constantCoverFirst_frobenius_lift_power
    [Fintype k] [Fintype E] [FiniteDimensional k E] [IsAlgClosed κ]
    (d : ArithmeticFirstQuotient (π).toMonoidHom.ker)
    (hd : arithmeticFirstProjection π d =
      FiniteField.frobeniusAlgEquivOfAlgebraic k κ) :
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
    let ι := (arithmeticPreimage (arithmeticFirstProjection π) G).toSubgroup.subtype.comp
      φ.toMonoidHom
    ∃ δ : ArithmeticFirstQuotient πE.toMonoidHom.ker,
      arithmeticFirstProjection πE δ = FiniteField.frobeniusAlgEquivOfAlgebraic E κ ∧
        ι δ = d ^ Module.finrank k E := by
  intro instLΩ πE φ ι
  let φE := FiniteField.frobeniusAlgEquivOfAlgebraic E κ
  let g := a.symm φE
  have hg : g.val = φE.restrictScalars k := by
    apply AlgEquiv.ext
    intro x
    exact (ha g x).symm.trans
      (congrArg (fun τ : Gal(κ/E) => τ x) (a.apply_symm_apply φE))
  have hlabel : arithmeticFirstProjection π (d ^ Module.finrank k E) = g.val := by
    rw [map_pow, hd, hg]
    exact (FiniteField.frobeniusAlgEquiv_restrictScalars k E κ).symm
  have hmem : arithmeticFirstProjection π (d ^ Module.finrank k E) ∈ G := by
    rw [hlabel]
    exact g.property
  let δ := φ.symm ⟨d ^ Module.finrank k E, hmem⟩
  have hδ : ι δ = d ^ Module.finrank k E :=
    congrArg Subtype.val (φ.apply_symm_apply _)
  have hmark : restrictedArithmetic (arithmeticFirstProjection π) G (φ δ) = g := by
    apply Subtype.ext
    change arithmeticFirstProjection π (ι δ) = g.val
    rw [hδ]
    exact hlabel
  refine ⟨δ, ?_, hδ⟩
  have h := constantCoverGenericFirstQuotientEquiv_arithmetic
    k κ Ω (j ≫ c) E G hfix a ha δ
  change a (restrictedArithmetic (arithmeticFirstProjection π) G (φ δ)) =
    arithmeticFirstProjection πE δ at h
  exact h.symm.trans ((congrArg a hmark).trans (a.apply_symm_apply φE))

end AnabelianGeometry.FiniteField.ArithmeticSection
