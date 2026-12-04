/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.ThreeStepQuotients.ThreeStepOriginalGeometricAction
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.SchemeIsoAlignedAmbientComparison
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GenericMixedArithmeticLift
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricAbelianCoefficientAction
public import Nyll.AnabelianGeometry.WeightFiltration.GeometricFiberAmbientConjugacy

/-! # Three-step outer action of an original scheme isomorphism -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory ProCGroups.Abelian.MixedAbelianProSigma
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame ProCGroups.Abelian

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- At the actual projected geometric generic points, a representative of
the scheme isomorphism's canonical outer class intertwines the full
geometric groups via the base-changed scheme morphism. -/
theorem exists_fullOuter_geometricSquare_of_schemeIso
    (k : Type) [Field k] [CharZero k] (hfg : Field.FG k)
    {X Y : Scheme} [IsIntegral X] [IsIntegral Y] [CompactSpace X] [CompactSpace Y]
    [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k)) [GeometricallyConnected g] :
    let K := AlgebraicClosure k
    let b := Spec.algebraMap k K
    let U := (pullback b f : Scheme)
    let V := (pullback b g : Scheme)
    ∀ [IsIntegral U] [IsIntegral V]
      (M : TameGenericMarking k K f) (N : TameGenericMarking k K g)
      (I : X ≅ Y) (hI : I.hom ≫ g = f),
    let Ω := SeparableClosure X.functionField
    let Λ := SeparableClosure Y.functionField
    let _ : Algebra U.functionField Ω := M.fieldAlgebra
    let _ : Algebra V.functionField Λ := N.fieldAlgebra
    let x := U.genericExtensionMorphism Ω
    let y := V.genericExtensionMorphism Λ
    let J := coefficientBaseChangeSchemeIso b f g I hI
    let p := arithmeticFundamentalGroupHom k K f (x ≫ pullback.snd b f)
    let q := arithmeticFundamentalGroupHom k K g (y ≫ pullback.snd b g)
    ∃ (r : OverQuotientEquiv p.toMonoidHom q.toMonoidHom)
      (t : fiber (x ≫ J.hom) ≅ fiber y),
      geometricOuterOfSchemeIso k f g (x ≫ pullback.snd b f)
        (y ≫ pullback.snd b g) I hI = OuterEquiv.mk r ∧
      ∀ z, fundamentalGroupHom (pullback.snd b g) y (t.conjAut (fundamentalGroupHom J.hom x z)) =
        r.val (fundamentalGroupHom (pullback.snd b f) x z) := by
  intro K b U V hU hV M N I hI Ω Λ algUΩ algVΛ x y J p q
  let : Algebra k Ω := M.baseAlgebra
  let : Algebra K Ω := M.geometricAlgebra
  let : IsScalarTower k K Ω := M.coefficientTower
  let : Algebra k Λ := N.baseAlgebra
  let : Algebra K Λ := N.geometricAlgebra
  let : IsScalarTower k K Λ := N.coefficientTower
  let : IsSepClosure U.functionField Ω := M.geometricClosure
  let : IsSepClosure V.functionField Λ := N.geometricClosure
  let : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  let : CharZero Λ := charZero_of_injective_algebraMap (algebraMap k Λ).injective
  let : IsAlgClosure U.functionField Ω := ⟨inferInstance, inferInstance⟩
  let : IsAlgClosure V.functionField Λ := ⟨inferInstance, inferInstance⟩
  obtain ⟨a₀, _, ha₀⟩ :=
    AnabelianGeometry.WeightFiltration.exists_schemeIso_genericAmbientEquiv J Ω Λ
  have hpt₀ : Spec.map (CommRingCat.ofHom a₀.toRingHom) ≫ y = x ≫ J.hom := ha₀
  have hξ :
      Spec.map (CommRingCat.ofHom a₀.toRingHom) ≫ ξ K Λ = ξ K Ω := by
    rw [← N.overCoefficient, ← Category.assoc, hpt₀, Category.assoc,
      coefficientBaseChangeSchemeIso_fst, M.overCoefficient]
  have hA : a₀.toRingHom.comp (algebraMap K Λ) = algebraMap K Ω := by
    have hR : CommRingCat.ofHom (a₀.toRingHom.comp (algebraMap K Λ)) =
        CommRingCat.ofHom (algebraMap K Ω) := by
      apply Spec.map_injective
      rw [CommRingCat.ofHom_comp, Spec.map_comp]
      exact hξ
    exact congrArg (fun u : CommRingCat.of K ⟶ CommRingCat.of Ω => u.hom) hR
  let a : Λ ≃ₐ[K] Ω := { a₀ with commutes' := fun z => DFunLike.congr_fun hA z }
  have hpt : Spec.map (CommRingCat.ofHom a.toRingEquiv.toRingHom) ≫ y = x ≫ J.hom := hpt₀
  have hx : (x ≫ pullback.snd b f) ≫ f = ξ k Ω := by
    rw [M.overOriginal]
    exact M.overBase
  have hy : (y ≫ pullback.snd b g) ≫ g = ξ k Λ := by
    rw [N.overOriginal]
    exact N.overBase
  have hxAlign := TameGenericMarking.aligned_overGeometricProjection k K f M hx
  have hyAlign := TameGenericMarking.aligned_overGeometricProjection k K g N hy
  obtain ⟨e, ⟨s, hs⟩, he⟩ := exists_schemeIso_marked_geometric_ambient_comparison
    k K f g I hI Ω Λ x y a hpt hx hy hxAlign hyAlign
  let t := eqToIso (congrArg fiber hpt.symm) ≪≫
    (fiberSourceIso y (Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.op)).symm
  have hClass : geometricOuterOfSchemeIso k f g
      (x ≫ pullback.snd b f) (y ≫ pullback.snd b g) I hI = OuterEquiv.mk e :=
    geometricOuterOfSchemeIso_eq_mk k f g _ _ hfg I hI e s hs
  exact ⟨e, t, hClass, fun z => (he z).symm⟩

/-- The canonical three-step outer map of a coefficient-linear isomorphism
induces the same full geometric abelian map as its base-changed isomorphism.
Both arithmetic generic markings use the actual chosen geometric lifts. -/
theorem exists_threeStepOuter_geometricAbelianAction_of_schemeIso
    (k : Type) [Field k] [CharZero k] (hfg : Field.FG k)
    {X Y : Scheme} [IsIntegral X] [IsIntegral Y] [CompactSpace X] [CompactSpace Y]
    [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k)) [GeometricallyConnected g] :
    let K := AlgebraicClosure k
    let b := Spec.algebraMap k K
    let U := (pullback b f : Scheme)
    let V := (pullback b g : Scheme)
    ∀ [IsIntegral U] [IsIntegral V]
      (M : TameGenericMarking k K f) (N : TameGenericMarking k K g)
      (I : X ≅ Y) (hI : I.hom ≫ g = f) (sigma : Set ℕ),
    let Ω := SeparableClosure X.functionField
    let Λ := SeparableClosure Y.functionField
    let _ : Algebra U.functionField Ω := M.fieldAlgebra
    let _ : Algebra V.functionField Λ := N.fieldAlgebra
    let x := U.genericExtensionMorphism Ω
    let y := V.genericExtensionMorphism Λ
    let J := coefficientBaseChangeSchemeIso b f g I hI
    ∃ t : fiber (x ≫ J.hom) ≅ fiber y,
      ContinuousMonoidHom.toContinuousMonoidHom
        (geometricAbelianActionOfThreeStepOuter k K f g x y sigma
          (threeStepOuterOfSchemeIso k f g (x ≫ pullback.snd b f) (y ≫ pullback.snd b g) I hI)) =
        geometricAbelianMap x y J.hom t := by
  intro K b U V hU hV M N I hI sigma Ω Λ algUΩ algVΛ x y J
  obtain ⟨e, t, hClass, he⟩ :=
    exists_fullOuter_geometricSquare_of_schemeIso k hfg f g M N I hI
  let p := arithmeticFundamentalGroupHom k K f (x ≫ pullback.snd b f)
  let q := arithmeticFundamentalGroupHom k K g (y ≫ pullback.snd b g)
  let d := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
    (fundamentalGroupHom J.hom x)
  refine ⟨t, ?_⟩
  change ContinuousMonoidHom.toContinuousMonoidHom
    (geometricAbelianActionOfThreeStepOuter k K f g x y sigma
      (OuterEquiv.threeStep p q (geometricOuterOfSchemeIso k f g _ _ I hI))) =
        TopologicalAbelianization.map d
  rw [hClass]
  apply geometricAbelianActionOfThreeStepOuter_mk_of_geometricSquare k K f g x y sigma
    (e.threeStep p q) d
  intro z
  change arithmeticThreeStepMk q.toMonoidHom.ker
      (e.val (fundamentalGroupHom (pullback.snd b f) x z)) =
    arithmeticThreeStepMk q.toMonoidHom.ker (fundamentalGroupHom (pullback.snd b g) y (d z))
  exact congrArg (arithmeticThreeStepMk q.toMonoidHom.ker) (he z).symm

end AnabelianGeometry.ArithmeticIsomorphisms
