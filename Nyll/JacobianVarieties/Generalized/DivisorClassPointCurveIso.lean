/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Generalized.CurveModulusIso
public import Nyll.JacobianVarieties.Generalized.DivisorClassPointScalarPullback

/-! # Transport of divisor-class points along isomorphisms of curve models -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite NeronModelInfra
open scoped CategoryTheory.MonObj

namespace AlgebraicCurve.CurveModel

universe u

open AlgebraicGeometry AlgebraicGeometry.GeneralizedJacobian RigidifiedLineBundle TopologicalSpace

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth
  filteredCommGrpHasColimitsOfShape

variable {K F : Type u} [Field K] [Field F] [Algebra K F] [HasPrincipalDivisors K F]
  (M N : CurveModel K F) [GeometricallyIntegral M.toBase] [GeometricallyIntegral N.toBase]
  {d d' : ℕ} (D : RelEffCartierDiv M.toBase d (𝟙 (Spec (.of K))))
  (D' : RelEffCartierDiv N.toBase d' (𝟙 (Spec (.of K))))
  (e : N.C ≅ M.C) (he : e.hom ≫ M.toBase = N.toBase)
  (a : D'.I.subscheme ≅ D.I.subscheme)
  (w : modulusCurveMap D' ≫ e.hom = a.hom ≫ modulusCurveMap D)

omit [HasPrincipalDivisors K F] in
private theorem selfAdjoinRangeEqTop :
    Algebra.adjoin F (Set.range (algebraMap K F)) = ⊤ := by
  apply top_unique
  intro x _
  exact Subalgebra.algebraMap_mem _ x

omit [HasPrincipalDivisors K F] in
private theorem selfRestrictConstants (q : Place K F) :
    q.restrictConstants F = q := by
  apply Place.ext
  ext x
  rw [Place.restrictConstants_toValuationSubring]
  change algebraMap F F x ∈ q.toValuationSubring ↔ x ∈ q.toValuationSubring
  simp only [Algebra.algebraMap_self, RingHom.id_apply]

private theorem selfPullbackConstants (A : Divisor K F) :
    Divisor.pullbackConstants K F A = A := by
  ext q
  rw [Divisor.pullbackConstants_apply, selfRestrictConstants]
  have h : (q.forgetConstants (K := K)).ramificationIndex F = 1 :=
    Place.ramificationIndex_forgetConstants_eq_one_of_adjoin_range_eq_top
      (K := K) (selfAdjoinRangeEqTop (K := K) (F := F)) q
  rw [h, Nat.cast_one, one_mul]

include w in
omit [HasPrincipalDivisors K F] [GeometricallyIntegral M.toBase]
  [GeometricallyIntegral N.toBase] in
private theorem modulusCurveIdeal_curveIso :
    modulusCurveIdeal D' = (modulusCurveIdeal D).comap e.hom := by
  have hs : IsPullback (modulusCurveMap D') a.hom e.hom (modulusCurveMap D) :=
    (IsPullback.of_horiz_isIso ⟨w.symm⟩).flip
  change (modulusCurveMap D').ker = (modulusCurveMap D).ker.comap e.hom
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, ← hs.isoPullback_hom_fst,
    Scheme.Hom.ker_comp_of_isIso]

variable (hfield : ∀ x : F, N.ffEquiv x =
  e.hom.functionFieldMap e.hom.surjective.denseRange (M.ffEquiv x))

include w hfield in
/-- Pulling the entire modulus through a curve isomorphism that preserves
the function-field coordinate gives the same multiplicity at each place. -/
theorem functionFieldModulus_curveIso :
    N.functionFieldModulus D' = M.functionFieldModulus D := by
  have hfield' (x : F) : N.ffEquiv (algebraMap F F x) =
      e.hom.functionFieldMap e.hom.surjective.denseRange (M.ffEquiv x) := by
    rw [Algebra.algebraMap_self, RingHom.id_apply]
    exact hfield x
  have hId := modulusCurveIdeal_curveIso M N D D' e a w
  ext q
  exact (M.functionFieldModulus_apply_of_constantPullback N e.hom e.hom.surjective.denseRange
    hfield' (selfAdjoinRangeEqTop (K := K) (F := F)) D D' hId q).trans
      (congrArg (M.functionFieldModulus D) (selfRestrictConstants q))

include hfield in
omit [GeometricallyIntegral M.toBase] [GeometricallyIntegral N.toBase] in
private theorem rigidifiedDivisorHom_curveIso
    (I : M.C.IdealSheafData) (hI : I.IsInvertible)
    (hI' : (I.comap e.hom).IsInvertible) (A : (M.cartierModulus I hI).divAway) :
    classesPullback e.hom (I.comapSubschemeTo e.hom) (I.comapSubschemeTo_subschemeι e.hom).symm
      (Additive.toMul (M.rigidifiedDivisorHom I hI A.val)) =
    Additive.toMul (N.rigidifiedDivisorHom (I.comap e.hom) hI' A.val) := by
  have hfield' (x : F) : N.ffEquiv (algebraMap F F x) =
      e.hom.functionFieldMap e.hom.surjective.denseRange (M.ffEquiv x) := by
    rw [Algebra.algebraMap_self, RingHom.id_apply]
    exact hfield x
  have h := M.pullback_rigidifiedDivisorHom_of_constantExtension N e.hom
    e.hom.surjective.denseRange hfield' (selfAdjoinRangeEqTop (K := K) (F := F))
    I hI hI' A
  rw [selfPullbackConstants] at h
  exact congrArg Additive.toMul h

include hfield in
omit [GeometricallyIntegral M.toBase]
  [GeometricallyIntegral N.toBase] in
private theorem modulusCurveIdeal_curveIso_of_modulus
    (hmod : N.functionFieldModulus D' = M.functionFieldModulus D) :
    modulusCurveIdeal D' = (modulusCurveIdeal D).comap e.hom := by
  have hfield' (x : F) : N.ffEquiv (algebraMap F F x) =
      e.hom.functionFieldMap e.hom.surjective.denseRange (M.ffEquiv x) := by
    rw [Algebra.algebraMap_self, RingHom.id_apply]
    exact hfield x
  let I := modulusCurveIdeal D
  let I' := modulusCurveIdeal D'
  let hI := modulusCurveIdeal_isInvertible D
  let hI' := modulusCurveIdeal_isInvertible D'
  have h := M.comap_eq_pointIdealProduct_restrictConstants N e.hom
    e.hom.surjective.denseRange hfield' (selfAdjoinRangeEqTop (K := K) (F := F)) I hI
  change I.comap e.hom =
    N.pointIdealProduct
      ((Divisor.pullbackConstants K F (M.functionFieldModulus D).toDivisor).mapRange Int.toNat rfl)
    at h
  rw [selfPullbackConstants, ← hmod] at h
  have hh : (N.functionFieldModulus D').toDivisor.mapRange Int.toNat rfl =
      N.functionFieldModulus D' := by
    ext q
    exact Int.toNat_natCast _
  rw [hh] at h
  exact (N.eq_pointIdealProduct_cartierModulus I' hI').trans h.symm

/-- Equality with the pullback ideal identifies the closed subschemes over a curve isomorphism. -/
theorem exists_modulusIso_of_comap
    {C C' A A' : Scheme.{u}} (e : C' ≅ C)
    (i : A ⟶ C) (i' : A' ⟶ C') [IsClosedImmersion i] [IsClosedImmersion i']
    (h : i'.ker = i.ker.comap e.hom) :
    ∃ a : A' ≅ A, i' ≫ e.hom = a.hom ≫ i := by
  let I := i.ker
  have H (J : C'.IdealSheafData) (hJ : J = I.comap e.hom) :
      ∃ a : J.subscheme ≅ I.subscheme, J.subschemeι ≫ e.hom = a.hom ≫ I.subschemeι := by
    subst J
    refine ⟨I.comapIso e.hom ≪≫ asIso (pullback.snd e.hom I.subschemeι), ?_⟩
    change _ = ((I.comapIso e.hom).hom ≫ pullback.snd _ _) ≫ I.subschemeι
    rw [Category.assoc, ← pullback.condition, Scheme.IdealSheafData.comapIso_hom_fst_assoc]
  obtain ⟨a, ha⟩ := H i'.ker h
  refine ⟨asIso i'.toImage ≪≫ a ≪≫ (asIso i.toImage).symm, ?_⟩
  change i' ≫ e.hom = (i'.toImage ≫ (a.hom ≫ (asIso i.toImage).inv)) ≫ i
  have hi : (asIso i.toImage).inv ≫ i = i.ker.subschemeι := by
    change (asIso i.toImage).inv ≫ i = i.imageι
    calc
      _ = (asIso i.toImage).inv ≫ (i.toImage ≫ i.imageι) :=
        congrArg ((asIso i.toImage).inv ≫ ·) i.toImage_imageι.symm
      _ = _ := (asIso i.toImage).inv_hom_id_assoc _
  rw [Category.assoc, Category.assoc, hi, ← ha, Scheme.Hom.toImage_imageι_assoc]

include hfield in
omit [GeometricallyIntegral M.toBase]
  [GeometricallyIntegral N.toBase] in
/-- Equal place multiplicities identify the full modulus schemes under an
isomorphism that preserves the function-field coordinate. -/
theorem exists_modulusIso_curveIso_of_modulus
    (hmod : N.functionFieldModulus D' = M.functionFieldModulus D) :
    ∃ a : D'.I.subscheme ≅ D.I.subscheme,
      modulusCurveMap D' ≫ e.hom = a.hom ≫ modulusCurveMap D :=
  exists_modulusIso_of_comap e _ _ (modulusCurveIdeal_curveIso_of_modulus M N D D' e hfield hmod)

include he w hfield in
/-- Under an isomorphism preserving the presented function field, the point
of a divisor class is carried to the point of the same divisor class. -/
theorem divisorClassPoint_curveIso_mkZero
    (A : (M.functionFieldModulus D).divAwayZero) :
    ∃ B : (N.functionFieldModulus D').divAwayZero, B.val = A.val ∧
      M.divisorClassPoint D ((M.functionFieldModulus D).mkZero A) ≫
          (groupSchemeCurveIso M.toBase N.toBase D D' e he a w).hom.hom.hom.hom =
        N.divisorClassPoint D' ((N.functionFieldModulus D').mkZero B) := by
  let I := modulusCurveIdeal D
  let I' := modulusCurveIdeal D'
  let hI := modulusCurveIdeal_isInvertible D
  let hI' := modulusCurveIdeal_isInvertible D'
  have hmod := M.functionFieldModulus_curveIso N D D' e a w hfield
  let B : (N.functionFieldModulus D').divAwayZero :=
    ⟨A.val, hmod.symm ▸ A.property⟩
  refine ⟨B, rfl, ?_⟩
  let z := Additive.toMul (M.rigidifiedDivisorHom I hI A.val)
  let z' := Additive.toMul (N.rigidifiedDivisorHom I' hI' B.val)
  have hId : I' = I.comap e.hom := modulusCurveIdeal_curveIso M N D D' e a w
  have hdata : ∃ g : I'.subscheme ⟶ I.subscheme,
      ∃ wg : I'.subschemeι ≫ e.hom = g ≫ I.subschemeι,
        classesPullback e.hom g wg z = z' := by
    have H (J : N.C.IdealSheafData) (hJ : J.IsInvertible) (hJ' : J = I.comap e.hom) :
        ∃ g : J.subscheme ⟶ I.subscheme,
          ∃ wg : J.subschemeι ≫ e.hom = g ≫ I.subschemeι,
            classesPullback e.hom g wg z =
              Additive.toMul (N.rigidifiedDivisorHom J hJ A.val) := by
      subst J
      exact ⟨I.comapSubschemeTo e.hom, (I.comapSubschemeTo_subschemeι e.hom).symm,
        M.rigidifiedDivisorHom_curveIso N e hfield I hI hJ ⟨A.val, A.property.1⟩⟩
    exact H I' hI' hId
  obtain ⟨g, wg, hz⟩ := hdata
  let T := Over.mk (𝟙 (Spec (.of K)))
  let x : modulusPicardZeroSubgroup M.toBase (modulusCurveMap D) T :=
    Additive.toMul (M.divisorClassPicardZeroEquiv D ((M.functionFieldModulus D).mkZero A))
  let y : modulusPicardZeroSubgroup N.toBase (modulusCurveMap D') T :=
    Additive.toMul (N.divisorClassPicardZeroEquiv D' ((N.functionFieldModulus D').mkZero B))
  have hxy : modulusCurveIsoZeroClassesEquiv e he a w T x = y := by
    apply Subtype.ext
    change modulusCurveIsoClassesEquiv e he a w (𝟙 (Spec (.of K)))
        (closedModulusIdentityClassesEquiv M.toBase (modulusCurveMap D) z) =
      closedModulusIdentityClassesEquiv N.toBase (modulusCurveMap D') z'
    exact (closedModulusIdentityClassesEquiv_curveIso e he a w g wg z).trans
      (congrArg (closedModulusIdentityClassesEquiv N.toBase (modulusCurveMap D')) hz)
  let J := Scheme.fppfTopology.over (Spec (.of K))
  let P' := modulusPicardZeroGroupPresheaf N.toBase (modulusCurveMap D')
  let v (b : modulusPicardZeroSubgroup N.toBase (modulusCurveMap D') T) :=
    (pointEquiv N.toBase D' T).symm (((toSheafify J P').app (op T)).hom b)
  exact (groupSchemeCurveIso_classifies_raw M.toBase N.toBase D D' e he a w x).trans
    (congrArg v hxy)

end AlgebraicCurve.CurveModel
