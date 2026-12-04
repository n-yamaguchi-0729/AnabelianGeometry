/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.Descent.DescendedSchemeIsoGeometricComparison
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MixedGeometricAction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricAbelianCoefficientAction
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.AllGenusAbelianIsoUniqueness

/-! # Descending an open curve isomorphism detected by its geometric abelian action -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.WeightFiltration AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.ArithmeticIsomorphisms

section EffectiveDescent

variable (k L K : Type) [Field k] [Field L] [Field K]
    [Algebra k L] [Algebra L K] [Algebra k K] [IsScalarTower k L K]
    [FiniteDimensional k L] [_root_.IsGalois k L] [IsSepClosure k K]
    [Normal k K] [CharZero K] [IsAlgClosed K]
    {X Y : Scheme} [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k)) [GeometricallyConnected f]

local notation "Ubar" => (pullback (specMap k K) f : Scheme)
local notation "Vbar" => (pullback (specMap k K) g : Scheme)
local notation "bX" => pullback.fst (specMap k K) f
local notation "bY" => pullback.fst (specMap k K) g
local notation "pX" => pullback.snd (specMap k K) f
local notation "θX" => coefficientBaseChangeIso k K f
local notation "θY" => coefficientBaseChangeIso k K g

variable [IsIntegral (Limits.pullback (Spec.algebraMap k K) f)]
    [CompactSpace (Limits.pullback (Spec.algebraMap k K) f : Scheme)]
    [ConnectedSpace (Limits.pullback (Spec.algebraMap k K) g : Scheme)]
    {F : Type} [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F) (j : Limits.pullback (Spec.algebraMap k K) f ⟶ M.C)
    [IsOpenImmersion j] (hj : DenseRange j)
    (hb : j ≫ M.toBase = Limits.pullback.fst (Spec.algebraMap k K) f)
    [Algebra F (Scheme.functionField (Limits.pullback (Spec.algebraMap k K) f))]
    (hfield : algebraMap F (Scheme.functionField (Limits.pullback (Spec.algebraMap k K) f)) =
      (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    [Algebra (Scheme.functionField (Limits.pullback (Spec.algebraMap k K) f)) Ω] [Algebra F Ω]
    [IsScalarTower F (Scheme.functionField (Limits.pullback (Spec.algebraMap k K) f)) Ω]
    [IsSepClosure (Scheme.functionField (Limits.pullback (Spec.algebraMap k K) f)) Ω]
    [IsSepClosure F Ω] [Algebra K Ω]
    [∀ p : M.openBoundaryPlaces j, Algebra p.val.toValuationSubring Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower p.val.toValuationSubring F Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower K p.val.toValuationSubring Ω]
    (Q : ∀ p : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω)) [∀ p, (Q p).IsMaximal]
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    (y : Spec (.of Λ) ⟶ Limits.pullback (Spec.algebraMap k K) g)

local notation "x" => Scheme.genericExtensionMorphism Ubar Ω

omit [Normal k K] in
include hj hb hfield Q hthree in
/-- A geometric isomorphism with the Galois-equivariant geometric abelian action
commutes with the actual coefficient automorphisms. -/
private theorem geometricIso_commutesWithCoefficients
    (I : Ubar ≅ Vbar) (hI : I.hom ≫ bY = bX) (t : fiber (x ≫ I.hom) ≅ fiber y)
    (hX : ∀ (σ : K ≃ₐ[k] K) (s : fiber (x ≫ (θX σ).hom) ≅ fiber x)
      (v : TopologicalAbelianization (Aut (fiber x))),
      geometricAbelianMap x x (θX σ).hom s v = geometricAbelianGaloisAction k K X f x σ⁻¹ v)
    (hY : ∀ (σ : K ≃ₐ[k] K) (s : fiber (y ≫ (θY σ).hom) ≅ fiber y)
      (v : TopologicalAbelianization (Aut (fiber y))),
      geometricAbelianMap y y (θY σ).hom s v = geometricAbelianGaloisAction k K Y g y σ⁻¹ v)
    (hA : ∀ (σ : K ≃ₐ[k] K) (v : TopologicalAbelianization (Aut (fiber x))),
      geometricAbelianMap x y I.hom t (geometricAbelianGaloisAction k K X f x σ v) =
        geometricAbelianGaloisAction k K Y g y σ (geometricAbelianMap x y I.hom t v))
    (σ : K ≃ₐ[k] K) : (θX σ).hom ≫ I.hom = I.hom ≫ (θY σ).hom := by
  let C := Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op
  let A := θX σ ≪≫ I
  let B := I ≪≫ θY σ
  let base := bY ≫ C.inv
  have hAproj : A.hom ≫ bY = bX ≫ C.hom := by
    change ((θX σ).hom ≫ I.hom) ≫ bY = bX ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)
    rw [Category.assoc, hI, coefficientBaseChangeIso_hom_fst]
  have hBproj : B.hom ≫ bY = bX ≫ C.hom := by
    change (I.hom ≫ (θY σ).hom) ≫ bY = bX ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)
    rw [Category.assoc, coefficientBaseChangeIso_hom_fst, ← Category.assoc, hI]
  have hbaseId : bX ≫ 𝟙 (Spec (.of K)) = j ≫ M.toBase :=
    (Category.comp_id (pullback.fst (specMap k K) f)).trans hb.symm
  have hAbase : A.hom ≫ base = j ≫ M.toBase := by
    dsimp only [base]
    rw [← Category.assoc, hAproj, Category.assoc, C.hom_inv_id]
    exact hbaseId
  have hBbase : B.hom ≫ base = j ≫ M.toBase := by
    dsimp only [base]
    rw [← Category.assoc, hBproj, Category.assoc, C.hom_inv_id]
    exact hbaseId
  obtain ⟨tX⟩ := nonempty_fiber_iso (x ≫ (θX σ).hom) x
  obtain ⟨tY⟩ := nonempty_fiber_iso (y ≫ (θY σ).hom) y
  obtain ⟨tA⟩ := nonempty_fiber_iso (x ≫ A.hom) y
  obtain ⟨tB⟩ := nonempty_fiber_iso (x ≫ B.hom) y
  have hLeft : geometricAbelianMap x y A.hom tA =
      (geometricAbelianMap x y I.hom t).comp (geometricAbelianMap x x (θX σ).hom tX) :=
    fullAbelianMap_comp (θX σ).hom I.hom x x y tX t tA
  have hRight : geometricAbelianMap x y B.hom tB =
      (geometricAbelianMap y y (θY σ).hom tY).comp (geometricAbelianMap x y I.hom t) :=
    fullAbelianMap_comp I.hom (θY σ).hom x y y t tY tB
  have hEq : geometricAbelianMap x y A.hom tA = geometricAbelianMap x y B.hom tB := by
    rw [hLeft, hRight]
    apply DFunLike.ext
    intro v
    change geometricAbelianMap x y I.hom t (geometricAbelianMap x x (θX σ).hom tX v) =
      geometricAbelianMap y y (θY σ).hom tY (geometricAbelianMap x y I.hom t v)
    rw [hX, hY]
    exact hA σ⁻¹ v
  let z := x ≫ I.hom
  obtain ⟨tz⟩ := nonempty_fiber_iso y z
  have hEq' : geometricAbelianMap x z A.hom (tA ≪≫ tz) =
      geometricAbelianMap x z B.hom (tB ≪≫ tz) := by
    rw [geometricAbelianMap_changeTarget, geometricAbelianMap_changeTarget, hEq]
  have hIso := openCurveIso_eq_of_fullAbelianAction_eq M j hj hfield Q hthree
    base z A B hAbase hBbase (tA ≪≫ tz) (tB ≪≫ tz) hEq'
  exact congrArg Iso.hom hIso

include hj hb hfield Q hthree in
/-- The finite-model isomorphism identified on the geometric abelianization
by the original mixed arithmetic equivalence descends to the original curves. -/
theorem exists_originalIso_of_geometricAbelianComparison
    (I₀ : pullback (specMap k L) f ≅ pullback (specMap k L) g)
    (hI₀ : I₀.hom ≫ pullback.fst (specMap k L) g = pullback.fst (specMap k L) f)
    (t : fiber (x ≫ (constantCoverIsoScalarExtension k L K f g I₀ hI₀).hom) ≅ fiber y)
    (hX : ∀ (σ : K ≃ₐ[k] K) (s : fiber (x ≫ (θX σ).hom) ≅ fiber x)
      (v : TopologicalAbelianization (Aut (fiber x))),
      geometricAbelianMap x x (θX σ).hom s v = geometricAbelianGaloisAction k K X f x σ⁻¹ v)
    (hY : ∀ (σ : K ≃ₐ[k] K) (s : fiber (y ≫ (θY σ).hom) ≅ fiber y)
      (v : TopologicalAbelianization (Aut (fiber y))),
      geometricAbelianMap y y (θY σ).hom s v = geometricAbelianGaloisAction k K Y g y σ⁻¹ v)
    (sigma : Set ℕ) :
    let p₁ := arithmeticFundamentalGroupHom k K f (x ≫ pX)
    let p₂ := arithmeticFundamentalGroupHom k K g (y ≫ pullback.snd (specMap k K) g)
    ∀ (E : ArithmeticQuotient sigma p₁.toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma p₂.toMonoidHom.ker)
      (hE : ∀ v, arithmeticProjection sigma p₂ (E v) = arithmeticProjection sigma p₁ v),
      (∀ v, geometricAbelianMap x y (constantCoverIsoScalarExtension k L K f g I₀ hI₀).hom t v =
        geometricAbelianEquivOfMixed k K f g x y sigma E hE v) →
      ∃ (J : X ≅ Y) (hJ : J.hom ≫ g = f),
        coefficientBaseChangeSchemeIso (specMap k K) f g J hJ =
          constantCoverIsoScalarExtension k L K f g I₀ hI₀ := by
  intro p₁ p₂ E hE hCompare
  let I := constantCoverIsoScalarExtension k L K f g I₀ hI₀
  have hI : I.hom ≫ bY = bX := constantCoverIsoScalarExtension_hom_base k L K f g I₀ hI₀
  have hA (σ : K ≃ₐ[k] K) (v : TopologicalAbelianization (Aut (fiber x))) :
      geometricAbelianMap x y I.hom t (geometricAbelianGaloisAction k K X f x σ v) =
        geometricAbelianGaloisAction k K Y g y σ (geometricAbelianMap x y I.hom t v) := by
    exact (hCompare _).trans
      ((geometricAbelianEquivOfMixed_equivariant k K f g x y sigma E hE σ v).trans
        (congrArg (geometricAbelianGaloisAction k K Y g y σ) (hCompare v).symm))
  have hequiv := geometricIso_commutesWithCoefficients k K f g M j hj hb hfield Q hthree y I hI t
    hX hY hA
  obtain ⟨J, hJ, hComp⟩ :=
    exists_schemeIso_of_geometricGalois_equivariant k L K f g (x ≫ pX) I₀ hI₀ hequiv
  exact ⟨J, hJ,
    (constantCoverIsoScalarExtension_eq_coefficientBaseChangeSchemeIso k L K f g I₀ hI₀ J hJ
      hComp).symm⟩
omit [IsSepClosure k K] [Normal k K] [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace Y] [QuasiSeparatedSpace Y] [GeometricallyConnected f] in
include hj hb hfield Q hthree in
/-- The geometric abelian comparison determines at most one original
curve isomorphism over the coefficient field. -/
theorem originalSchemeIso_eq_of_geometricAbelianAction_eq
    (I J : X ≅ Y) (hI : I.hom ≫ g = f) (hJ : J.hom ≫ g = f)
    (A : TopologicalAbelianization (Aut (fiber x)) → TopologicalAbelianization (Aut (fiber y))) :
    let Ibar := coefficientBaseChangeSchemeIso (specMap k K) f g I hI
    let Jbar := coefficientBaseChangeSchemeIso (specMap k K) f g J hJ
    ∀ (tI : fiber (x ≫ Ibar.hom) ≅ fiber y) (tJ : fiber (x ≫ Jbar.hom) ≅ fiber y),
      (∀ z, geometricAbelianMap x y Ibar.hom tI z = A z) →
      (∀ z, geometricAbelianMap x y Jbar.hom tJ z = A z) → I = J := by
  intro Ibar Jbar tI tJ hAI hAJ
  let a := specMap k K
  have hIbar : Ibar.hom ≫ bY = j ≫ M.toBase :=
    (coefficientBaseChangeSchemeIso_fst a f g I hI).trans hb.symm
  have hJbar : Jbar.hom ≫ bY = j ≫ M.toBase :=
    (coefficientBaseChangeSchemeIso_fst a f g J hJ).trans hb.symm
  have hmaps : geometricAbelianMap x y Ibar.hom tI = geometricAbelianMap x y Jbar.hom tJ :=
    DFunLike.ext _ _ fun z => (hAI z).trans (hAJ z).symm
  let z := x ≫ Ibar.hom
  obtain ⟨tz⟩ := nonempty_fiber_iso y z
  have hEq : geometricAbelianMap x z Ibar.hom (tI ≪≫ tz) =
      geometricAbelianMap x z Jbar.hom (tJ ≪≫ tz) := by
    rw [geometricAbelianMap_changeTarget, geometricAbelianMap_changeTarget, hmaps]
  have he := openCurveIso_eq_of_fullAbelianAction_eq M j hj hfield Q hthree
    bY z Ibar Jbar hIbar hJbar (tI ≪≫ tz) (tJ ≪≫ tz) hEq
  let r := pullback.snd a f
  let _ : Epi r := Flat.epi_of_flat_of_surjective r
  have hprojI := coefficientBaseChangeSchemeIso_snd a f g I hI
  have hprojJ := coefficientBaseChangeSchemeIso_snd a f g J hJ
  apply Iso.ext
  apply (cancel_epi r).mp
  exact hprojI.symm.trans ((congrArg (fun E : Ubar ≅ Vbar =>
    E.hom ≫ pullback.snd a g) he).trans hprojJ)


end EffectiveDescent

end AnabelianGeometry.ArithmeticIsomorphisms
