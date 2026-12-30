/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.AffineGeometricKernelCenter
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.CharacteristicZeroCurveIsomMaps
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OverQuotient.FiniteQuotientConjugacy
public import Nyll.AnabelianGeometry.GrothendieckConjecture.Full.NumberField.AffineCurves.NumberFieldFullCofinalCovers
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.ThreeStep.AffineCurves.NumberFieldThreeStepAffineIsom
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.ThreeStepQuotients.ThreeStepSchemeGeometricAction

/-! # Full tame and étale reconstruction of affine curves over number fields -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.ArithmeticIsomorphisms

open ProCGroups.ProC

/-- A marked geometric outer isomorphism of the full original étale
fundamental groups is induced by an actual affine curve isomorphism
over the number field. -/
theorem exists_numberFieldAffineIso_with_given_fullOuterClass
    (k : Type) [Field k] [NumberField k] {C D : Scheme} [IsIntegral C] [IsIntegral D]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (U : C.Opens) (V : D.Opens) [IsAffine U] [IsAffine V]
    (hU : (U : Set C).Nonempty) (hV : (V : Set D).Nonempty) :
    let K := AlgebraicClosure k
    let _ : Nonempty U := hU.to_subtype
    let _ : Nonempty V := hV.to_subtype
    let _ : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
    let _ : IsIntegral V := isIntegral_of_isOpenImmersion V.ι
    let f := U.ι ≫ c
    let g := V.ι ≫ d
    let b := Spec.algebraMap k K
    let Xbar := (pullback b f : Scheme)
    let Ybar := (pullback b g : Scheme)
    let hIntXbar : IsIntegral Xbar := originalGeometricOpen_isIntegral k K c U.ι
    let hIntYbar : IsIntegral Ybar := originalGeometricOpen_isIntegral k K d V.ι
    let M := tameGenericMarking k K f
    let N := tameGenericMarking k K g
    let Ω := SeparableClosure (U : Scheme).functionField
    let Λ := SeparableClosure (V : Scheme).functionField
    let _ : IrreducibleSpace Xbar := @irreducibleSpace_of_isIntegral Xbar hIntXbar
    let _ : IrreducibleSpace Ybar := @irreducibleSpace_of_isIntegral Ybar hIntYbar
    let _ : Algebra Xbar.functionField Ω := M.fieldAlgebra
    let _ : Algebra Ybar.functionField Λ := N.fieldAlgebra
    let x := Xbar.genericExtensionMorphism Ω
    let y := Ybar.genericExtensionMorphism Λ
    let x₀ := x ≫ pullback.snd b f
    let y₀ := y ≫ pullback.snd b g
    let p := arithmeticFundamentalGroupHom k K f x₀
    let q := arithmeticFundamentalGroupHom k K g y₀
    let _ : GeometricallyIntegral g := GeometricallyIntegral.comp_of_isOpenImmersion V.ι d
    let _ : GeometricallyConnected g := GeometricallyIrreducible.geometricallyConnected g
    (0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c U.ι) : ℤ)) →
    ∀ Ψ : OuterEquiv p.toMonoidHom q.toMonoidHom,
    ∃ (I : (U : Scheme) ≅ V) (hI : I.hom ≫ g = f),
      geometricOuterOfSchemeIso k f g x₀ y₀ I hI = Ψ := by
  intro K hUne hVne hUi hVi f g b Xbar Ybar hXi hYi M N Ω Λ hIrrX hIrrY algX algY x y x₀ y₀ p q
    hGeom gConnected hHyper Ψ
  induction Ψ using Quotient.inductionOn with
  | h F =>
    let Φ := F.val
    have hΦ : ∀ z, q (Φ z) = p z := F.property
    obtain ⟨ΦG, hΦG, _⟩ := exists_geometricEquiv_equivariant_of_arithmeticEquiv
      k K U V f g x y Φ hΦ
    let sigma : Set ℕ := Set.univ
    have hPrime : ∃ ℓ ∈ sigma, ℓ.Prime := ⟨2, Set.mem_univ 2, Nat.prime_two⟩
    let e := F.threeStep p q
    have hAb := geometricAbelianActionOfThreeStepOuter_mk_of_geometricSquare k K f g x y sigma e
      (ContinuousMonoidHom.ofClass ΦG) (fun z => by
        change arithmeticThreeStepCongr p q Φ hΦ
            (arithmeticThreeStepMk p.ker (fundamentalGroupHom (pullback.snd b f) x z)) =
          arithmeticThreeStepMk q.ker (fundamentalGroupHom (pullback.snd b g) y (ΦG z))
        rw [arithmeticThreeStepCongr_apply_mk, hΦG])
    obtain ⟨I, ⟨hI, s, hs⟩, _⟩ :=
      numberFieldEtaleThreeStepAffineCurveReconstruction k c d U V hU hV hHyper sigma hPrime
        (OuterEquiv.mk e)
    let Ibar := coefficientBaseChangeSchemeIso b f g I hI
    obtain ⟨G, t, hGClass, hG⟩ := exists_fullOuter_geometricSquare_of_schemeIso
      k (inferInstance : Field.FG k) f g M N I hI
    have hIbar : Ibar.hom ≫ pullback.fst b g = pullback.fst b f :=
      coefficientBaseChangeSchemeIso_fst b f g I hI
    let A := ContinuousMonoidHom.ofClass (TopologicalAbelianization.congr ΦG)
    have hIAb : geometricAbelianMap x y Ibar.hom t = A := by
      refine (geometricAbelianMap_eq_at_paths x y Ibar.hom t s).trans (DFunLike.ext _ _ ?_)
      intro z
      exact (hs z).trans (DFunLike.congr_fun hAb z)
    let Cker := ProCGroups.kernelContinuousMulEquiv Φ p.toMonoidHom q.toMonoidHom hΦ
    have hCenterX := affineHyperbolic_geometricKernel_center_eq_bot k K c U.ι hHyper x
    have hCenterY : Subgroup.center q.toMonoidHom.ker = ⊥ := by
      rw [← Subgroup.map_center_eq Cker.toMulEquiv, hCenterX, Subgroup.map_bot]
    have hClosed : IsClosed (q.toMonoidHom.ker : Set π₁ᵉᵗ(y₀)) :=
      ContinuousMonoidHom.isClosed_ker q
    refine ⟨I, hI, hGClass.trans ?_⟩
    symm
    apply (OuterEquiv.mk_eq_mk_iff F G).mpr
    apply (geometricInnerRelated_iff_geometric_in_arithmetic_finite_quotients F G
      hClosed hCenterY).mpr
    intro Q
    obtain ⟨J, hJ, hJAb, hFinite⟩ :=
      exists_numberFieldCofinalFullCover_geometricRealization k c d U V hU hV hHyper
        Φ hΦ ΦG hΦG Q
    obtain ⟨u⟩ := nonempty_fiber_iso (x ≫ J.hom) y
    let : IsSepClosure Xbar.functionField Ω := M.geometricClosure
    have hEq : J = Ibar :=
      coefficientSchemeIso_eq_of_geometricAbelianAction_eq_of_affineHyperbolic
        c U.ι (pullback.fst b g) y J Ibar hJ hIbar u t hHyper ((hJAb u).trans hIAb.symm)
    subst J
    obtain ⟨ζ, hζ⟩ := hFinite t
    let jX := fundamentalGroupHom (pullback.snd b f) x
    let jY := fundamentalGroupHom (pullback.snd b g) y
    let eX := geometricFundamentalGroupKernelEquiv k K U f x
    let eY := geometricFundamentalGroupKernelEquiv k K V g y
    let qQ := ProCGroups.ProC.OpenNormalSubgroup.quotientProj Q
    refine ⟨eY ζ, fun v => ?_⟩
    let a := eX.symm v
    have ha : jX a = v.val := congrArg Subtype.val (eX.apply_symm_apply v)
    calc
      qQ (G.val v) = qQ (G.val (jX a)) := congrArg (fun z => qQ (G.val z)) ha.symm
      _ = qQ (jY (t.conjAut (fundamentalGroupHom Ibar.hom x a))) := congrArg qQ (hG a).symm
      _ = qQ (jY (ζ * ΦG a * ζ⁻¹)) := hζ a
      _ = qQ ((eY ζ : π₁ᵉᵗ(y₀)) * F.val v * (eY ζ : π₁ᵉᵗ(y₀))⁻¹) := by
        have hs : jY (ΦG a) = Φ (jX a) := hΦG a
        change qQ _ = qQ (jY ζ * Φ v.val * (jY ζ)⁻¹)
        rw [map_mul jY, map_mul jY, map_inv jY, hs, ha]

section AffineEtaleIsom

variable (k : Type) [Field k] [NumberField k] {C D : Scheme} [IsIntegral C] [IsIntegral D]
  (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
  [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
  [GeometricallyIntegral c] [GeometricallyIntegral d]
  (U : C.Opens) (V : D.Opens) [IsAffine U] [IsAffine V]
  (hU : (U : Set C).Nonempty) (hV : (V : Set D).Nonempty)

/-- The arithmetic projection of an open curve at its geometric generic point. -/
noncomputable abbrev affineEtaleGenericProjection
    (k : Type) [Field k] [NumberField k] {C : Scheme} [IsIntegral C] (c : C ⟶ Spec (.of k))
    [GeometricallyIntegral c] (U : C.Opens) (hU : (U : Set C).Nonempty) :=
  let _ : Nonempty U := hU.to_subtype
  let _ : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
  let f := U.ι ≫ c
  let K := AlgebraicClosure k
  let b := Spec.algebraMap k K
  let X := (pullback b f : Scheme)
  let hIntX : IsIntegral X := originalGeometricOpen_isIntegral k K c U.ι
  let Ω := SeparableClosure (U : Scheme).functionField
  let _ : IrreducibleSpace X := @irreducibleSpace_of_isIntegral X hIntX
  let _ : Algebra X.functionField Ω := (tameGenericMarking k K f).fieldAlgebra
  let x := X.genericExtensionMorphism Ω ≫ pullback.snd b f
  arithmeticFundamentalGroupHom k K f x

local notation "Uₖ" => Over.mk (U.ι ≫ c)
local notation "Vₖ" => Over.mk (V.ι ≫ d)
local notation "gᵤ" => (SmoothProperCurve.geometricGenus k c : ℤ)
local notation "rᵤ" => (Nat.card (GeometricBoundaryPoint k (AlgebraicClosure k) c U.ι) : ℤ)
local notation "π₁ᵉᵗ(U)" => affineEtaleGenericProjection k c U hU
local notation "π₁ᵉᵗ(V)" => affineEtaleGenericProjection k d V hV
local notation "Isomᵒᵘᵗ[Gₖ](" p ", " q ")" =>
  OuterEquiv (ContinuousMonoidHom.toMonoidHom p) (ContinuousMonoidHom.toMonoidHom q)

/-- **Affine étale Isom theorem over a number field.** Let `U` and `V` be nonempty
affine opens of smooth proper geometrically integral curves over `k`. Write `gᵤ` for
the geometric genus of the compactification of `U`, and `rᵤ` for its number of
geometric punctures. If `U` is hyperbolic, taking the étale fundamental group gives
a bijection from curve isomorphisms over `k` to continuous group isomorphisms over
`Gₖ = Gal(k̄/k)`, modulo conjugation by the geometric fundamental group of `V`. -/
@[expose]
noncomputable def numberFieldEtaleAffineCurveIsomEquiv
    (hHyper : 0 < 2 * gᵤ - 2 + rᵤ) :
    (Uₖ ≅ Vₖ) ≃ Isomᵒᵘᵗ[Gₖ](π₁ᵉᵗ(U), π₁ᵉᵗ(V)) := by
  let K := AlgebraicClosure k
  let _ : Nonempty U := hU.to_subtype
  let _ : Nonempty V := hV.to_subtype
  let _ : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
  let _ : IsIntegral V := isIntegral_of_isOpenImmersion V.ι
  let f := U.ι ≫ c
  let g := V.ι ≫ d
  let b := Spec.algebraMap k K
  let Xbar := (pullback b f : Scheme)
  let Ybar := (pullback b g : Scheme)
  let hIntXbar : IsIntegral Xbar := originalGeometricOpen_isIntegral k K c U.ι
  let hIntYbar : IsIntegral Ybar := originalGeometricOpen_isIntegral k K d V.ι
  let M := tameGenericMarking k K f
  let N := tameGenericMarking k K g
  let Ω := SeparableClosure (U : Scheme).functionField
  let Λ := SeparableClosure (V : Scheme).functionField
  let _ : IrreducibleSpace Xbar := @irreducibleSpace_of_isIntegral Xbar hIntXbar
  let _ : IrreducibleSpace Ybar := @irreducibleSpace_of_isIntegral Ybar hIntYbar
  let _ : Algebra Xbar.functionField Ω := M.fieldAlgebra
  let _ : Algebra Ybar.functionField Λ := N.fieldAlgebra
  let x := Xbar.genericExtensionMorphism Ω
  let y := Ybar.genericExtensionMorphism Λ
  let x₀ := x ≫ pullback.snd b f
  let y₀ := y ≫ pullback.snd b g
  let p := arithmeticFundamentalGroupHom k K f x₀
  let q := arithmeticFundamentalGroupHom k K g y₀
  let _ : GeometricallyIntegral g := GeometricallyIntegral.comp_of_isOpenImmersion V.ι d
  let _ : GeometricallyConnected g := GeometricallyIrreducible.geometricallyConnected g
  change (Over.mk f ≅ Over.mk g) ≃ OuterEquiv p.toMonoidHom q.toMonoidHom
  let forget := Over.forget (Spec (.of k))
  let map (I : Over.mk f ≅ Over.mk g) :=
    geometricOuterOfSchemeIso k f g x₀ y₀ (forget.mapIso I) I.hom.w
  refine Equiv.ofBijective map ⟨?_, ?_⟩
  · intro I J h
    exact geometricAbelianActionOfThreeStepOuter_schemeIso_injective k c d U.ι V.ι hHyper Set.univ
      (congrArg (fun z => geometricAbelianActionOfThreeStepOuter k K f g x y Set.univ
        (OuterEquiv.threeStep p q z)) h)
  · intro Ψ
    obtain ⟨I, hI, hAction⟩ :=
      exists_numberFieldAffineIso_with_given_fullOuterClass k c d U V hU hV hHyper Ψ
    refine ⟨Over.isoMk I hI, ?_⟩
    exact hAction

end AffineEtaleIsom

/-- The actual tame curve-isomorphism map is a bijection with the
outer isomorphisms over the absolute Galois group, modulo geometric inner
automorphisms. This uses the characteristic-zero comparison. -/
@[expose]
noncomputable def numberFieldTameAffineCurveIsomEquiv
    (k : Type) [Field k] [NumberField k] {C D : Scheme} [IsIntegral C] [IsIntegral D]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (U : C.Opens) (V : D.Opens) [IsAffine U] [IsAffine V]
    (hU : (U : Set C).Nonempty) (hV : (V : Set D).Nonempty) :
    let K := AlgebraicClosure k
    let _ : Nonempty U := hU.to_subtype
    let _ : Nonempty V := hV.to_subtype
    let _ : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
    let _ : IsIntegral V := isIntegral_of_isOpenImmersion V.ι
    let f := U.ι ≫ c
    let g := V.ι ≫ d
    let b := Spec.algebraMap k K
    let Xbar := (pullback b f : Scheme)
    let Ybar := (pullback b g : Scheme)
    let hIntXbar : IsIntegral Xbar := originalGeometricOpen_isIntegral k K c U.ι
    let hIntYbar : IsIntegral Ybar := originalGeometricOpen_isIntegral k K d V.ι
    let M := tameGenericMarking k K f
    let N := tameGenericMarking k K g
    let Ω := SeparableClosure (U : Scheme).functionField
    let Λ := SeparableClosure (V : Scheme).functionField
    let _ : IrreducibleSpace Xbar := @irreducibleSpace_of_isIntegral Xbar hIntXbar
    let _ : IrreducibleSpace Ybar := @irreducibleSpace_of_isIntegral Ybar hIntYbar
    let _ : Algebra Xbar.functionField Ω := M.fieldAlgebra
    let _ : Algebra Ybar.functionField Λ := N.fieldAlgebra
    let x := Xbar.genericExtensionMorphism Ω
    let y := Ybar.genericExtensionMorphism Λ
    let x₀ := x ≫ pullback.snd b f
    let y₀ := y ≫ pullback.snd b g
    let _ : GeometricallyIntegral g := GeometricallyIntegral.comp_of_isOpenImmersion V.ι d
    let _ : GeometricallyConnected g := GeometricallyIrreducible.geometricallyConnected g
    (0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c U.ι) : ℤ)) →
    let pT := tameArithmeticProjection k K c U.ι x₀
    let qT := tameArithmeticProjection k K d V.ι y₀
    (Over.mk f ≅ Over.mk g) ≃ OuterEquiv pT.toMonoidHom qT.toMonoidHom := by
  intro K hUne hVne hUi hVi f g b Xbar Ybar hXi hYi M N Ω Λ hIrrX hIrrY algX algY x y x₀ y₀
    hGeom gConnected hHyper pT qT
  exact (numberFieldEtaleAffineCurveIsomEquiv k c d U V hU hV hHyper).trans
    (etaleTameGeometricOuterEquivOfCharZero k K c U.ι x₀ d V.ι y₀)

end AnabelianGeometry.ArithmeticIsomorphisms
