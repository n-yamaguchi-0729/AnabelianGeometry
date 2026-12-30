/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ProperCurves.ProperHilbertFixedPoints
public import Nyll.AnabelianGeometry.FiniteField.ProperGeometricHilbertDetection
public import Nyll.EtaleFundamentalGroups.GaloisCovers.PointedHilbertAmbient
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.NativeConstantGeometricKernel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGaloisNaturality
public import Nyll.AlgebraicCurves.Models.Construction.GenericSourceCurveModel
public import Nyll.ProCGroups.Abelian.FirstQuotientGeometricKernel
public import Nyll.AlgebraicCurves.Models.Sections.RationalSectionBoundaryPlace
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.GaloisCohomology.FieldTheory.FiniteFrobeniusTower
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.GlobalClassFields.HilbertClassFieldConstruction
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-!
# Native all-prime fixed-point vanishing on a pointed proper curve

Every nontrivial original geometric abelian class is detected by an actual
rationally pointed abelian cover over finite constants. The literal
covering map identifies its geometric kernel with the original one.
Raising the original arithmetic lift to the constant degree preserves the
fixed class and gives the exact Frobenius label over the enlarged field.

The native Hilbert norm theorem then fixes the entire original covering
field image, contradicting the detected moved coefficient. This proves
vanishing in the entire first geometric kernel, including characteristic
primary torsion, without a primewise recombination hypothesis.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve EtaleFundamentalGroups ProCGroups.Abelian TopologicalSpace

namespace AnabelianGeometry.FiniteField

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

private theorem firstGeometric_fixed_pow {P Γ : Type*} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [T2Space P] [Group Γ] [TopologicalSpace Γ]
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
    (g : P) (y : π.toMonoidHom.ker)
    {δ : ArithmeticFirstQuotient π.toMonoidHom.ker}
    {a : (arithmeticFirstProjection π).toMonoidHom.ker}
    (hg : arithmeticFirstMk π.toMonoidHom.ker g = δ)
    (hy : arithmeticFirstGeometricEquiv π
      (TopologicalAbelianization.mk π.toMonoidHom.ker y) = a)
    (ha : MulAut.conjNormal δ a = a) (t : ℕ) :
    TopologicalAbelianization.mk π.toMonoidHom.ker (MulAut.conjNormal (g ^ t) y) =
      TopologicalAbelianization.mk π.toMonoidHom.ker y := by
  have hc := arithmeticFirstGeometricEquiv_conjugation π (g ^ t)
    (TopologicalAbelianization.mk π.toMonoidHom.ker y)
  rw [conjugationTopologicalAbelianizationContinuousAut_toMulAut_apply_mk,
    quotientConjugationTopologicalAbelianizationMap_mk_apply_mk] at hc
  apply (arithmeticFirstGeometricEquiv π).injective
  rw [hc, map_pow, hg, hy]
  clear hc
  induction t with
  | zero => rw [pow_zero, map_one, MulAut.one_apply]
  | succ t ih => rw [pow_succ', map_mul, MulAut.mul_apply, ih, ha]

private theorem lift_nontrivial_fixed_point {P Γ G : Type*}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    [Group Γ] [TopologicalSpace Γ] [Group G] [TopologicalSpace G]
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
    (q : G →ₜ* P) (hq : Function.Surjective q)
    (δ : ArithmeticFirstQuotient π.toMonoidHom.ker)
    (a : (arithmeticFirstProjection π).toMonoidHom.ker)
    (ha : MulAut.conjNormal δ a = a) (hane : a ≠ 1) :
    ∃ ρ σ : G, π (q ρ) = arithmeticFirstProjection π δ ∧
      ∃ hσ : π (q σ) = 1,
      let y : π.toMonoidHom.ker := ⟨q σ, hσ⟩
      TopologicalAbelianization.mk π.toMonoidHom.ker y ≠ 1 ∧
        ∀ t : ℕ, TopologicalAbelianization.mk π.toMonoidHom.ker
          (MulAut.conjNormal (q ρ ^ t) y) = TopologicalAbelianization.mk π.toMonoidHom.ker y := by
  let A := arithmeticFirstGeometricEquiv π
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel π.toMonoidHom.ker) δ
  obtain ⟨ρ, hρg⟩ := hq g
  have hρδ : arithmeticFirstMk π.toMonoidHom.ker (q ρ) = δ :=
    (congrArg (arithmeticFirstMk π.toMonoidHom.ker) hρg).trans hg
  obtain ⟨x, hx⟩ := arithmeticFirstGeometricMap_surjective π a
  obtain ⟨σ, hσx⟩ := hq x.val
  have hσ : π (q σ) = 1 := (congrArg π hσx).trans x.property
  refine ⟨ρ, σ, congrArg (arithmeticFirstProjection π) hρδ, hσ, ?_⟩
  intro y
  have hyx : y = x := Subtype.ext hσx
  have hya : A (TopologicalAbelianization.mk π.toMonoidHom.ker y) = a :=
    (congrArg (arithmeticFirstGeometricMap π) hyx).trans hx
  refine ⟨?_, firstGeometric_fixed_pow π (q ρ) y hρδ hya ha⟩
  intro hz
  apply hane
  rw [← hya, hz, map_one]

private theorem frobenius_power_over_constants
    {k κ K Ω : Type*} [Field k] [Fintype k] [Field κ] [Field K] [Field Ω]
    [Algebra k κ] [Algebra κ Ω] [Algebra K Ω] [Algebra.IsAlgebraic k κ]
    (E : Type*) [Field E] [Fintype E] [Algebra k E] [Algebra E κ]
    [IsScalarTower k E κ] [Algebra.IsAlgebraic E κ]
    (ρ : Gal(Ω/K)) (n : ℕ)
    (hρκ : ∀ z : κ, ρ (algebraMap κ Ω z) =
      algebraMap κ Ω ((FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n) z))
    (z : κ) : (ρ ^ Module.finrank k E) (algebraMap κ Ω z) =
      algebraMap κ Ω ((FiniteField.frobeniusAlgEquivOfAlgebraic E κ ^ n) z) := by
  let d := Module.finrank k E
  let φk := FiniteField.frobeniusAlgEquivOfAlgebraic k κ
  let φE := FiniteField.frobeniusAlgEquivOfAlgebraic E κ
  let restriction : Gal(κ/E) →* Gal(κ/k) :=
    { toFun τ := τ.restrictScalars k
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hφ : restriction φE = φk ^ d := FiniteField.frobeniusAlgEquiv_restrictScalars k E κ
  have hφpow : restriction (φE ^ n) = (φk ^ n) ^ d := by
    rw [map_pow, hφ, ← pow_mul, ← pow_mul, Nat.mul_comm d n]
  have hρκpow (t : ℕ) (z : κ) : (ρ ^ t) (algebraMap κ Ω z) =
      algebraMap κ Ω (((φk ^ n) ^ t) z) := by
    induction t with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ t ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, hρκ, pow_succ', AlgEquiv.mul_apply]
  exact (hρκpow d z).trans (congrArg (algebraMap κ Ω)
    (congrArg (fun τ : Gal(κ/k) => τ z) hφpow.symm))

private theorem pointed_transport {Ω : Type uGeom} [Field Ω] [IsSepClosed Ω]
    {V S : Scheme.{uGeom}} (g : V ⟶ S)
      (x : Spec (.of Ω) ⟶ V) (y : Spec (.of Ω) ⟶ S) (h : x ≫ g = y)
      (z : π₁ᵉᵗ(x)) : pointedFundamentalGroupHom g x y h z =
        continuousConjAut (eqToIso (congrArg fiber h)) (fundamentalGroupHom g x z) := by
    subst y
    rfl

private theorem tower_of_generic_square
    {K L Ω : Type uGeom} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra L Ω] [Algebra K Ω]
    {C V : Scheme.{uGeom}} (j : Spec (.of K) ⟶ C) [IsPreimmersion j]
    (jE : Spec (.of L) ⟶ V) (w : V ⟶ C)
    (hg : Spec.algebraMap K L ≫ j = jE ≫ w)
    (hp : (Spec.algebraMap L Ω ≫ jE) ≫ w = Spec.algebraMap K Ω ≫ j) :
    IsScalarTower K L Ω := by
  apply IsScalarTower.of_algebraMap_eq'
  suffices h : CommRingCat.ofHom (algebraMap K Ω) =
      CommRingCat.ofHom ((algebraMap L Ω).comp (algebraMap K L)) from
    congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of Ω => f.hom) h
  apply Spec.map_injective
  apply (cancel_mono j).mp
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hg, ← Category.assoc]
  exact hp.symm

/-- Every nonzero Frobenius power has trivial fixed subgroup in the
entire original first geometric kernel of a proper curve with its actual
rational point. The original generic field, ambient closure, arithmetic
map and first quotient are retained throughout. -/
theorem properArithmeticFirstKernel_frobenius_fixed_eq_one
    {k κ : Type uGeom} [Field k] [Fintype k] [Field κ]
    [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
    {C : Scheme.{uGeom}} [IsIntegral C] [IsNormalIntegral C]
    (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : Spec (.of k) ⟶ C) (hε : ε ≫ c = 𝟙 _)
    (K Ω : Type uGeom) [Field K] [Field Ω]
    [Algebra k K] [Algebra k Ω] [Algebra K Ω] [Algebra κ Ω]
    [IsScalarTower k K Ω] [IsScalarTower k κ Ω]
    [IsSepClosure K Ω] [IsSepClosed Ω]
    (j : Spec (.of K) ⟶ C) [IsDominant j] [IsPreimmersion j]
    (hjbase : j ≫ c = ξ k K) (n : ℕ) (hn : n ≠ 0) :
    let π := arithmeticFundamentalGroupHom k κ c (ξ K Ω ≫ j)
    ∀ δ : ArithmeticFirstQuotient π.toMonoidHom.ker,
      arithmeticFirstProjection π δ =
        FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
    ∀ a : (arithmeticFirstProjection π).toMonoidHom.ker,
      MulAut.conjNormal δ a = a → a = 1 := by
  intro π δ hδ a ha
  have hCnoetherian : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  have hCcompact : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
  have hCquasiSeparated : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated c
  have hCgeometricallyConnected : GeometricallyConnected c :=
    AlgebraicGeometry.geometricallyConnected_of_geometricallyIrreducible c
  let q := fieldSourceAbsoluteGaloisHom K Ω j
  have hcompact : CompactSpace π.toMonoidHom.ker :=
    isCompact_iff_compactSpace.mp (ProCGroups.ContinuousMonoidHom.isClosed_ker π).isCompact
  by_contra hane
  obtain ⟨ρ, σ, hρδ, hσ, hnon, hfixed⟩ := lift_nontrivial_fixed_point π q
    (fieldSourceAbsoluteGaloisHom_surjective K Ω j) δ a ha hane
  let y : π.toMonoidHom.ker := ⟨q σ, hσ⟩
  have hbase : (ξ K Ω ≫ j) ≫ c = ξ k Ω := by
    rw [Category.assoc, hjbase, fieldGeometricPoint_comp k K Ω]
  have hρrestriction : (ρ.restrictScalars k).restrictNormal κ =
      FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n :=
    (fieldSource_arithmetic_restriction_of_finite_base k K κ Ω c j hbase ρ).symm.trans
      (hρδ.trans hδ)
  have hρκ (b : κ) : ρ (algebraMap κ Ω b) =
      algebraMap κ Ω (((FiniteField.frobeniusAlgEquivOfAlgebraic k κ) ^ n) b) := by
    have h := AlgEquiv.restrictNormal_commutes (ρ.restrictScalars k) κ b
    rw [hρrestriction] at h
    exact h.symm
  obtain ⟨E, hE, hCEconnected, N, hN, hNcomm, s, hs, hNIntegral,
      i, hiC, hiE, b, hb⟩ :=
    exists_pointed_constantFunctionField_detecting_geometricAbelianization
      k K κ Ω c ε hε j hjbase σ hσ hnon
  have hEfiniteDimensional : FiniteDimensional k E := hE
  have hEfinite : Finite E := Module.finite_of_finite k
  let hEfintype : Fintype E := Fintype.ofFinite E
  have hEκsep : IsSepClosure E κ :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  let bE := Spec.map (CommRingCat.ofHom (algebraMap k E))
  let CE := pullback c bE
  let cE := pullback.snd c bE
  let εE : Spec (.of E) ⟶ CE := pullback.lift (bE ≫ ε) (𝟙 _)
    (by rw [Category.assoc, hε, Category.comp_id, Category.id_comp])
  have hεE : εE ≫ cE = 𝟙 _ := pullback.lift_snd _ _ _
  have hCEconn : ConnectedSpace CE := hCEconnected
  have hconstantEtale : IsFiniteEtale bE := constantField_specMap_isFiniteEtale k E
  let W : FiniteEtale C := FiniteEtale.mk (pullback.fst c bE)
  let wC : CE ⟶ C := W.hom
  let wX : W.left ⟶ C := W.hom
  let cW : W.left ⟶ Spec (.of E) := cE
  have : ConnectedSpace W.left := hCEconnected
  have hWconnected : IsConnected W := isConnected_of_connectedSpace_left W
  have hCEIntegral : IsIntegral CE := isIntegral_left_of_isConnected_finiteEtale W
  have hCEnormal : IsNormalIntegral CE := isNormalIntegral_left_of_isConnected_finiteEtale W
  have : IsIntegral W.left := hCEIntegral
  have : IsNormalIntegral W.left := hCEnormal
  have hCEnoetherian : IsLocallyNoetherian CE := isLocallyNoetherian_left_finiteEtale W
  have hNGalois : IsGalois N := hN
  have hNcommutative : IsMulCommutative (Aut N) := hNcomm
  have hNint : IsIntegral N.left := hNIntegral
  let L := CE.functionField
  let aEL : Algebra E L := (baseToFunctionField cE).toAlgebra
  let aLN : Algebra L N.left.functionField := finiteEtaleFunctionFieldAlgebra N
  let iL : L →+* Ω := i.comp (algebraMap L N.left.functionField)
  let aLΩ : Algebra L Ω := iL.toAlgebra
  let aEκ : Algebra E κ := IntermediateField.toAlgebra E
  let aEΩ : Algebra E Ω := ((algebraMap κ Ω).comp E.val.toRingHom).toAlgebra
  let smulEκ : SMul E κ := aEκ.toSMul
  let smulEΩ : SMul E Ω := aEΩ.toSMul
  have hEκΩ : IsScalarTower E κ Ω :=
    IsScalarTower.of_algebraMap_eq (R := E) (S := κ) (A := Ω) (fun _ => rfl)
  have hkEΩ : IsScalarTower k E Ω := IsScalarTower.of_algebraMap_eq (fun z => by
    rw [IsScalarTower.algebraMap_apply k κ Ω,
      IsScalarTower.algebraMap_apply k E κ]; rfl)
  have hiLE : iL.comp (algebraMap E L) = algebraMap E Ω :=
    (finiteEtaleFunctionFieldEmbedding_restrict_constants cE N i).trans hiE
  have hELΩ : IsScalarTower E L Ω :=
    IsScalarTower.of_algebraMap_eq (fun z => (RingHom.congr_fun hiLE z).symm)
  let jE : Spec (.of L) ⟶ W.left := CE.fromSpecStalk (genericPoint CE)
  have : IsDominant jE := AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint CE
  have : IsPreimmersion jE :=
    inferInstanceAs (IsPreimmersion (CE.fromSpecStalk (genericPoint CE)))
  have hpoint : (ξ L Ω ≫ jE) ≫ wX = ξ K Ω ≫ j := by
    have hrestrict : Spec.map (CommRingCat.ofHom iL) ≫
        CE.fromSpecStalk (genericPoint CE) =
        (Spec.map (CommRingCat.ofHom i) ≫
          N.left.fromSpecStalk (genericPoint N.left)) ≫ N.hom :=
      finiteEtaleFunctionFieldEmbedding_restrict_generic N i
    exact (congrArg (fun g : Spec (.of Ω) ⟶ CE => g ≫ wC) hrestrict).trans hiC
  let M₀ : CurveModel k K := CurveModel.ofGenericFieldSource c j hjbase
  let ME : CurveModel E L := CurveModel.ofSmoothProperCurve cE
  let akL : Algebra k L := ((algebraMap E L).comp (algebraMap k E)).toAlgebra
  have hkEL : IsScalarTower k E L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let aKL : Algebra K L := M₀.constantModelAlgebra ME (Iso.refl _)
  have hkKL : IsScalarTower k K L :=
    M₀.constantModel_isScalarTower ME (Iso.refl _) (Category.id_comp _)
  have hgeneric : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ j = jE ≫ wC := by
    have h := M₀.constantModelAlgebra_genericSource ME (Iso.refl _)
    rw [CurveModel.ofGenericFieldSource_generic c j hjbase] at h
    change Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ j =
      (Spec.map (𝟙 (.of L)) ≫ jE) ≫ 𝟙 CE ≫ wC at h
    rw [Spec.map_id] at h
    exact h.trans (congrArg₂ (· ≫ ·) (Category.id_comp jE) (Category.id_comp wC))
  have hKLΩ : IsScalarTower K L Ω := tower_of_generic_square j jE wC hgeneric hpoint
  have hLΩsep : IsSepClosure L Ω :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
  have hgen : Algebra.adjoin K (Set.range (algebraMap E L)) = ⊤ :=
    (M₀.constantModel_isIntegral_and_adjoin ME (Iso.refl _) (Category.id_comp _)).2
  have hbaseSource : jE ≫ cW = ξ E L := fromSpecStalk_genericPoint_comp_base cE
  have hbaseE : (ξ L Ω ≫ jE) ≫ cW = ξ E Ω := by
    rw [Category.assoc, hbaseSource, fieldGeometricPoint_comp E L Ω]
  let πE := arithmeticFundamentalGroupHom E κ cW (ξ L Ω ≫ jE)
  let qE := fieldSourceAbsoluteGaloisHom L Ω jE
  let p := pointedFundamentalGroupHom wX (ξ L Ω ≫ jE) (ξ K Ω ≫ j) hpoint
  obtain ⟨eG, heG⟩ := exists_nativeConstantGeometricKernelEquiv
    k E K L κ Ω c W cW j jE hbase hbaseE hpoint hgen
  have heGpoint : ∀ z : πE.toMonoidHom.ker, (eG z).val = p z.val := heG
  have hsource (τ : Gal(Ω/L)) : p (qE τ) = q (τ.restrictScalars K) :=
    (pointed_transport wX (ξ L Ω ≫ jE) (ξ K Ω ≫ j) hpoint (qE τ)).trans
      (fieldSourceAbsoluteGaloisHom_naturality K L Ω wX jE j hpoint τ)
  have hσκ := fieldSource_arithmeticKernel_fixes_constants k K κ Ω c j hbase σ hσ
  have hσL : ∀ z : L, σ (algebraMap L Ω z) = algebraMap L Ω z :=
    constantFunctionField_fixed_of_fixed_constants hgen σ (fun z => by
      rw [IsScalarTower.algebraMap_apply E κ Ω]
      exact hσκ (algebraMap E κ z))
  let σE : Gal(Ω/L) := AlgEquiv.ofCommutes σ.toRingEquiv hσL
  have hσE : πE (qE σE) = 1 :=
    (fieldSource_arithmeticKernel_iff_fixes_constants E L κ Ω cW jE hbaseE σE).mpr hσκ
  let yE : πE.toMonoidHom.ker := ⟨qE σE, hσE⟩
  have hey : eG yE = y := by
    apply Subtype.ext
    exact (heGpoint yE).trans (hsource σE)
  let d := Module.finrank k E
  let φE := FiniteField.frobeniusAlgEquivOfAlgebraic E κ
  have hρEκ (z : κ) : (ρ ^ d) (algebraMap κ Ω z) =
      algebraMap κ Ω ((φE ^ n) z) :=
    frobenius_power_over_constants (k := k) E ρ n hρκ z
  have hρL : ∀ z : L, (ρ ^ d) (algebraMap L Ω z) = algebraMap L Ω z :=
    constantFunctionField_fixed_of_fixed_constants hgen (ρ ^ d) (fun z => by
      rw [IsScalarTower.algebraMap_apply E κ Ω, hρEκ, (φE ^ n).commutes z])
  let ρE : Gal(Ω/L) := AlgEquiv.ofCommutes (ρ ^ d).toRingEquiv hρL
  have hpρ : p (qE ρE) = q (ρ ^ d) := hsource ρE
  have hfixedQ : TopologicalAbelianization.mk π.toMonoidHom.ker
        (MulAut.conjNormal (p (qE ρE)) (eG yE)) =
      TopologicalAbelianization.mk π.toMonoidHom.ker (eG yE) := by
    rw [hpρ, hey, map_pow q]
    exact hfixed d
  have hfixedE : TopologicalAbelianization.mk πE.toMonoidHom.ker
        (MulAut.conjNormal (qE ρE) yE) =
      TopologicalAbelianization.mk πE.toMonoidHom.ker yE :=
    topologicalAbelianization_fixed_of_kernelEquiv πE.toMonoidHom
      π.toMonoidHom p.toMonoidHom eG heGpoint (qE ρE) yE hfixedQ
  have hcurveE : IsCurveOver E L :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one cE
      (RingEquiv.refl _) (fun _ => rfl)
  have hftE : Algebra.EssFiniteType E L := essFiniteType_functionField cE
  obtain ⟨aRE, hERE, hfunctionE, _⟩ :=
    IsCurveOver.exists_separating_ratFunc_algebra (K := E) (F := L)
  let _ : Algebra (RatFunc E) L := aRE
  have hEtower : IsScalarTower E (RatFunc E) L := hERE
  have hEfunction : FunctionField E L := hfunctionE
  have hεClosedImmersion : IsClosedImmersion εE := isClosedImmersion_of_comp_eq_id cE εE hεE
  have hεrange : Set.range εE = {εE (IsLocalRing.closedPoint E)} :=
    Set.range_eq_singleton_iff.mpr fun z => congrArg εE (Subsingleton.elim _ _)
  let z : closedPoints CE := ⟨εE (IsLocalRing.closedPoint E),
    mem_closedPoints_iff.mpr
      ((congrArg (fun S : Set CE => IsClosed S) hεrange).mp
        εE.isClosedEmbedding.isClosed_range)⟩
  let v := ME.placeOfPoint z
  have hv : v.deg = 1 := (Place.isRational_iff_deg_eq_one v).mp
    (ME.isRational_placeOfPoint_of_section εE hεE z rfl)
  let H := FunctionField.hilbertClassField E L {v} (Finset.singleton_nonempty _)
  let iH : H.val →ₐ[L] Ω := IsSepClosed.lift
  have hHilbert : ∀ z : H.val, σE (iH z) = iH z :=
    properHilbertSource_fixed_of_geometricAbelianization_fixed E κ cE v hv Ω iH
      ρE σE n hn hρEκ hσE hfixedE
  have hcover := finiteEtaleFunctionFieldEmbedding_fixed_of_hilbertImage_fixed
    E cE N Ω i z εE hεE rfl s hs iH σE.toRingEquiv hHilbert
  exact hb (hcover b)

end AnabelianGeometry.FiniteField
