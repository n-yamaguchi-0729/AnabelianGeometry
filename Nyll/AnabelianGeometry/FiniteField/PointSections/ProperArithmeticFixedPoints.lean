/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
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

attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant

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
  have hCgeometricallyConnected : GeometricallyConnected c := by
    constructor
    intro F _ f Y fst snd h
    have hY : IsIntegral Y := GeometricallyIntegral.geometrically_isIntegral f fst snd h
    infer_instance
  let q := fieldSourceAbsoluteGaloisHom K Ω j
  have hcompact : CompactSpace π.toMonoidHom.ker :=
    isCompact_iff_compactSpace.mp (ProCGroups.ContinuousMonoidHom.isClosed_ker π).isCompact
  let A := arithmeticFirstGeometricEquiv π
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel π.toMonoidHom.ker) δ
  obtain ⟨ρ, hρg⟩ := fieldSourceAbsoluteGaloisHom_surjective K Ω j g
  have hρδ : arithmeticFirstMk π.toMonoidHom.ker (q ρ) = δ :=
    (congrArg (arithmeticFirstMk π.toMonoidHom.ker) hρg).trans hg
  obtain ⟨x, hx⟩ := arithmeticFirstGeometricMap_surjective π a
  obtain ⟨σ, hσx⟩ := fieldSourceAbsoluteGaloisHom_surjective K Ω j x.val
  have hσ : π (q σ) = 1 := (congrArg π hσx).trans x.property
  let y : π.toMonoidHom.ker := ⟨q σ, hσ⟩
  have hyx : y = x := Subtype.ext hσx
  have hya : A (TopologicalAbelianization.mk π.toMonoidHom.ker y) = a :=
    (congrArg (arithmeticFirstGeometricMap π) hyx).trans hx
  by_contra hane
  have hnon : TopologicalAbelianization.mk π.toMonoidHom.ker y ≠ 1 := by
    intro hz
    apply hane
    rw [← hya, hz, map_one]
  have hfixedPower (t : ℕ) :
      TopologicalAbelianization.mk π.toMonoidHom.ker
          (MulAut.conjNormal (q (ρ ^ t)) y) =
        TopologicalAbelianization.mk π.toMonoidHom.ker y := by
    have hpow : MulAut.conjNormal (δ ^ t) a = a := by
      induction t with
      | zero => rw [pow_zero, map_one, MulAut.one_apply]
      | succ t ih => rw [pow_succ', map_mul, MulAut.mul_apply, ih, ha]
    have hqpow : arithmeticFirstMk π.toMonoidHom.ker (q (ρ ^ t)) = δ ^ t := by
      rw [map_pow, map_pow, hρδ]
    have hc := arithmeticFirstGeometricEquiv_conjugation π (q (ρ ^ t))
      (TopologicalAbelianization.mk π.toMonoidHom.ker y)
    rw [conjugationTopologicalAbelianizationContinuousAut_toMulAut_apply_mk,
      quotientConjugationTopologicalAbelianizationMap_mk_apply_mk] at hc
    apply A.injective
    rw [hc, hqpow, hya]
    exact hpow
  have hbase : (ξ K Ω ≫ j) ≫ c = ξ k Ω := by
    rw [Category.assoc, hjbase, fieldGeometricPoint_comp k K Ω]
  have hρlabel : π (q ρ) = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n :=
    (congrArg (arithmeticFirstProjection π) hρδ).trans hδ
  have hρrestriction : (ρ.restrictScalars k).restrictNormal κ =
      FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n :=
    (fieldSource_arithmetic_restriction_of_finite_base k K κ Ω c j hbase ρ).symm.trans
      hρlabel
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
  have : IsDominant jE := genericPoint_isDominant CE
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
    have hsource : Spec.map (𝟙 (.of L)) ≫ jE = jE :=
      (congrArg (fun f : Spec (.of L) ⟶ Spec (.of L) => f ≫ jE)
        (Spec.map_id (.of L))).trans (Category.id_comp jE)
    exact h.trans ((congrArg (fun f : Spec (.of L) ⟶ CE => f ≫ 𝟙 CE ≫ wC)
      hsource).trans (congrArg (fun f : CE ⟶ C => jE ≫ f) (Category.id_comp wC)))
  have hiLK : iL.comp (algebraMap K L) = algebraMap K Ω := by
    have hpointC : (Spec.map (CommRingCat.ofHom iL) ≫ jE) ≫ wC = ξ K Ω ≫ j := hpoint
    have hbundled : CommRingCat.ofHom (iL.comp (algebraMap K L)) =
        CommRingCat.ofHom (algebraMap K Ω) := by
      apply Spec.map_injective
      apply (cancel_mono j).mp
      calc
        Spec.map (CommRingCat.ofHom (iL.comp (algebraMap K L))) ≫ j =
            (Spec.map (CommRingCat.ofHom iL) ≫
              Spec.map (CommRingCat.ofHom (algebraMap K L))) ≫ j := by
          rw [CommRingCat.ofHom_comp, Spec.map_comp]
        _ = Spec.map (CommRingCat.ofHom iL) ≫
            (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ j) := Category.assoc _ _ _
        _ = Spec.map (CommRingCat.ofHom iL) ≫ (jE ≫ wC) :=
          congrArg (fun f => Spec.map (CommRingCat.ofHom iL) ≫ f) hgeneric
        _ = (Spec.map (CommRingCat.ofHom iL) ≫ jE) ≫ wC := (Category.assoc _ _ _).symm
        _ = ξ K Ω ≫ j := hpointC
    exact congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of Ω => f.hom) hbundled
  have hKLΩ : IsScalarTower K L Ω :=
    IsScalarTower.of_algebraMap_eq (fun z => (RingHom.congr_fun hiLK z).symm)
  have hLΩsep : IsSepClosure L Ω :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
  have hgen : Algebra.adjoin K (Set.range (algebraMap E L)) = ⊤ :=
    (M₀.constantModel_isIntegral_and_adjoin ME (Iso.refl _) (Category.id_comp _)).2
  have hbaseSource : jE ≫ cW = ξ E L := fromSpecStalk_genericPoint_comp_base cE
  have hbaseE : (ξ L Ω ≫ jE) ≫ cW = ξ E Ω :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun g : Spec (.of L) ⟶ Spec (.of E) => ξ L Ω ≫ g) hbaseSource).trans
        (fieldGeometricPoint_comp E L Ω))
  let πE := arithmeticFundamentalGroupHom E κ cW (ξ L Ω ≫ jE)
  let qE := fieldSourceAbsoluteGaloisHom L Ω jE
  let p := pointedFundamentalGroupHom wX (ξ L Ω ≫ jE) (ξ K Ω ≫ j) hpoint
  obtain ⟨eG, heG⟩ := exists_nativeConstantGeometricKernelEquiv
    k E K L κ Ω c W cW j jE hbase hbaseE hpoint hgen
  have heGpoint : ∀ z : πE.toMonoidHom.ker, (eG z).val = p z.val := heG
  have htransport {V S : Scheme.{uGeom}} (g : V ⟶ S)
      (x : Spec (.of Ω) ⟶ V) (y : Spec (.of Ω) ⟶ S) (h : x ≫ g = y)
      (z : π₁ᵉᵗ(x)) : pointedFundamentalGroupHom g x y h z =
        continuousConjAut (eqToIso (congrArg fiber h)) (fundamentalGroupHom g x z) := by
    subst y
    rfl
  have hsource (τ : Gal(Ω/L)) : p (qE τ) = q (τ.restrictScalars K) :=
    (htransport wX (ξ L Ω ≫ jE) (ξ K Ω ≫ j) hpoint (qE τ)).trans
      (fieldSourceAbsoluteGaloisHom_naturality K L Ω wX jE j hpoint τ)
  have hσκ := fieldSource_arithmeticKernel_fixes_constants k K κ Ω c j hbase σ hσ
  have hσL : ∀ z : L, σ (algebraMap L Ω z) = algebraMap L Ω z :=
    constantFunctionField_fixed_of_fixed_constants hgen σ (fun z => by
      rw [IsScalarTower.algebraMap_apply E κ Ω]
      exact hσκ (algebraMap E κ z))
  let σE : Gal(Ω/L) := { σ.toRingEquiv with commutes' := hσL }
  have hσE : πE (qE σE) = 1 :=
    (fieldSource_arithmeticKernel_iff_fixes_constants E L κ Ω cW jE hbaseE σE).mpr hσκ
  let yE : πE.toMonoidHom.ker := ⟨qE σE, hσE⟩
  have hey : eG yE = y := by
    apply Subtype.ext
    exact (heGpoint yE).trans (hsource σE)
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
  have hρEκ (z : κ) : (ρ ^ d) (algebraMap κ Ω z) =
      algebraMap κ Ω ((φE ^ n) z) :=
    (hρκpow d z).trans (congrArg (algebraMap κ Ω)
      (congrArg (fun τ : Gal(κ/k) => τ z) hφpow.symm))
  have hρL : ∀ z : L, (ρ ^ d) (algebraMap L Ω z) = algebraMap L Ω z :=
    constantFunctionField_fixed_of_fixed_constants hgen (ρ ^ d) (fun z => by
      rw [IsScalarTower.algebraMap_apply E κ Ω, hρEκ, (φE ^ n).commutes z])
  let ρE : Gal(Ω/L) := { (ρ ^ d).toRingEquiv with commutes' := hρL }
  have hpρ : p (qE ρE) = q (ρ ^ d) := hsource ρE
  have hfixedQ : TopologicalAbelianization.mk π.toMonoidHom.ker
        (MulAut.conjNormal (p (qE ρE)) (eG yE)) =
      TopologicalAbelianization.mk π.toMonoidHom.ker (eG yE) :=
    (congrArg₂ (fun (g : π₁ᵉᵗ(ξ K Ω ≫ j)) (z : π.toMonoidHom.ker) =>
      TopologicalAbelianization.mk π.toMonoidHom.ker (MulAut.conjNormal g z)) hpρ hey).trans
        ((hfixedPower d).trans
          (congrArg (TopologicalAbelianization.mk π.toMonoidHom.ker) hey.symm))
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
