/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceIsoTensorUnit
public import Nyll.AlgebraicCurves.Geometry.Picard.AbelJacobi.AbelJacobiFamily
public import Nyll.AlgebraicCurves.Geometry.Picard.Divisors.InvModuleProdKerGraphTensorModulePowIsoPointDifferenceModule
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOfH0
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.IEqProdKerGraphAlgClosed
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.IdealProductDivisor
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.RelativeDivisorEulerCharTensorLineBundleEq
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.RelativeDivisorIEqZeroSchemeIdealEulerCharEqSmoothFibre
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor

/-! # Effective representatives of numerically trivial line bundles -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open GoodReductionJacobian AlgebraicCurve MonoidalCategory

theorem nonzeroHom_of_positiveH0 {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    (V : X.TwoAffineOpenCover) (L : X.Modules)
    (pos : 0 < Module.finrank K (V.sectionsOf p L).H0) : ∃ s : 𝟙_ X.Modules ⟶ L, s ≠ 0 := by
  obtain ⟨e, _⟩ := V.exists_linearEquiv_sectionsOf_H0 p L
  have : Nontrivial (V.sectionsOf p L).H0 :=
    Module.nontrivial_of_finrank_pos (R := K) pos
  have : Nontrivial (𝟙_ X.Modules ⟶ L) :=
    ((Scheme.Modules.unitHomEquivTop L).symm.trans e.toEquiv).nontrivial
  exact exists_ne 0

theorem nonzeroHom_of_positiveEuler {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    (V : X.TwoAffineOpenCover) (L : X.Modules)
    (pos : 0 < (Module.finrank K (V.sectionsOf p L).H0 : ℤ) -
      Module.finrank K (V.sectionsOf p L).H1) : ∃ s : 𝟙_ X.Modules ⟶ L, s ≠ 0 :=
  nonzeroHom_of_positiveH0 p V L (by omega)

section Representatives

variable {R : Type u} [CommRing R] {C T : Scheme.{u}} {c : C ⟶ Spec (.of R)}

/-- The degree of a thickening of the marked section is its multiplicity. -/
theorem exists_marked_multiple [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (.of R))) c) (t : T ⟶ Spec (.of R)) (n : ℕ) :
    ∃ B : RelEffCartierDiv c n t, B.I = sectionIdeal c ε t ^ n := by
  induction n with
  | zero =>
    refine ⟨RelEffCartierDiv.empty c t, ?_⟩
    rw [RelEffCartierDiv.empty_I, pow_zero, Scheme.IdealSheafData.one_eq_top]
  | succ n ih =>
    obtain ⟨B, eq⟩ := ih
    let pt := RelEffCartierDiv.ofPoint c (t ≫ ε.val)
      (show (t ≫ ε.val) ≫ c = t by rw [Category.assoc, ε.property, Category.comp_id])
    obtain ⟨D, hD⟩ := B.exists_I_eq_mul pt
    exact ⟨D, hD.trans (by rw [eq, pow_succ] ; rfl)⟩

/-- An effective divisor can be prescribed as the negative part whenever
adding it to a degree-zero class gives a positive Euler characteristic. -/
theorem exists_effectiveDifference [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] {K : Type u} [Field K] [IsAlgClosed K]
    {s : Spec (.of K) ⟶ Spec (.of R)} {n : ℕ} (B : RelEffCartierDiv c n s)
    {L : (pullback c s).Modules} (hL : Scheme.Modules.IsInvertible L)
    (V : (pullback c s).TwoAffineOpenCover)
    (degree : V.eulerNumber (pullback.snd c s) L = V.eulerNumber (pullback.snd c s) (𝟙_ _))
    (pos : 0 < V.eulerNumber (pullback.snd c s) (𝟙_ _) + n) :
    ∃ E : RelEffCartierDiv c n s, Nonempty (E.lineBundle ⊗ B.I.module ≅ L) := by
  let p := pullback.snd c s
  have : IsIntegral (pullback c s) := GeometricallyIntegral.geometrically_isIntegral
    (f := c) s (pullback.fst c s) p (IsPullback.of_hasPullback c s)
  have : SmoothOfRelativeDimension 1 p := SmoothOfRelativeDimension.pullback_snd 1 c s
  have shift : V.eulerNumber p (L ⊗ B.lineBundle) = V.eulerNumber p (𝟙_ _) + n :=
    (B.eulerChar_tensor_lineBundle_eq s L hL V).trans
      (congrArg (· + (n : ℤ)) degree)
  obtain ⟨σ, hσ⟩ := nonzeroHom_of_positiveEuler p V (L ⊗ B.lineBundle)
    (lt_of_lt_of_eq pos shift.symm)
  have inv := hL.tensor B.isInvertible_I.isInvertible_invModule
  obtain ⟨E, _, e, _⟩ :=
    RelEffCartierDiv.exists_I_eq_zeroSchemeIdeal_of_eulerChar_eq_of_smooth_fibre
      (f := c) s inv σ hσ V n shift
  obtain ⟨cancel⟩ :=
    Scheme.IdealSheafData.IsInvertible.nonempty_invModule_tensor_module_iso B.isInvertible_I
  let i : E.lineBundle ⊗ B.I.module ≅ L :=
    (e.symm ⊗ᵢ Iso.refl _) ≪≫ (α_ _ _ _) ≪≫ (Iso.refl _ ⊗ᵢ cancel) ≪≫ (ρ_ _)
  exact ⟨E, ⟨i⟩⟩

end Representatives

/-- Euler numbers commute with transport of the cover across an isomorphism. -/
theorem eulerNumber_transport {k : Type u} [Field k] {X Y : Scheme.{u}}
    {x : X ⟶ Spec (.of k)} {y : Y ⟶ Spec (.of k)} (φ : X ≅ Y) (baseEq : φ.hom ≫ y = x)
    (U : X.TwoAffineOpenCover) (V : Y.TwoAffineOpenCover)
    (fst : U.U0 = φ.hom ⁻¹ᵁ V.U0) (snd : U.U1 = φ.hom ⁻¹ᵁ V.U1)
    {F : X.Modules} {G : Y.Modules} (e : F ≅ (Scheme.Modules.pullback φ.hom).obj G) :
    U.eulerNumber x F = V.eulerNumber y G := by
  obtain ⟨W, left, right, ⟨d₀⟩, ⟨d₁⟩⟩ :=
    Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso x y φ baseEq V G F e
  have hw : U = W :=
    Scheme.TwoAffineOpenCover.cover_ext (fst.trans left.symm) (snd.trans right.symm)
  subst U
  unfold Scheme.TwoAffineOpenCover.eulerNumber
  rw [d₀.finrank_eq, d₁.finrank_eq]

theorem sectionIdeal_basePoint {k : Type u} [Field k] {A : Scheme.{u}}
    {a : A ⟶ Spec (.of k)} [IsSeparated a] (ε : SchemeHomOver (𝟙 _) a) :
    sectionIdeal a ε (𝟙 _) = (RelEffCartierDiv.ofPoint a ε.val ε.property).I := by
  have h : (𝟙 _ ≫ ε.val) ≫ a = 𝟙 _ := by rw [Category.id_comp, ε.property]
  exact congrArg (fun F => F.I) (RelEffCartierDiv.ofPoint_congr a (Category.id_comp _) h ε.property)

theorem points_of_eulerNumber_eq {k : Type u} [Field k] [IsAlgClosed k] {A : Scheme.{u}}
    {a : A ⟶ Spec (.of k)} [IsProper a] [SmoothOfRelativeDimension 1 a] [GeometricallyIntegral a]
    (ε : SchemeHomOver (𝟙 _) a) (V : A.TwoAffineOpenCover)
    {L : A.Modules} (inv : Scheme.Modules.IsInvertible L)
    (degree : V.eulerNumber a L = V.eulerNumber a (𝟙_ _)) :
    ∃ P : List (SchemeHomOver (𝟙 _) a),
      Nonempty ((Scheme.Modules.pullback (pullback.fst a (𝟙 _))).obj L ≅
        pointsSubBasepointModule ε P) := by
  let t := 𝟙 (Spec (.of k))
  let p := pullback.snd a t
  let φ := asIso (pullback.fst a t)
  have baseEq : φ.hom ≫ a = p := pullback.condition.trans (Category.comp_id _)
  let M := (Scheme.Modules.pullback φ.hom).obj L
  obtain ⟨U, l, r, ⟨d₀⟩, ⟨d₁⟩⟩ :=
    Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso p a φ baseEq V L M (Iso.refl _)
  have num : U.eulerNumber p M = U.eulerNumber p (𝟙_ _) := by
    refine Eq.trans ?_ (degree.trans (eulerNumber_transport φ baseEq U V l r
      (Scheme.Modules.pullbackTensorUnitObjIso φ.hom).symm).symm)
    unfold Scheme.TwoAffineOpenCover.eulerNumber
    rw [d₀.finrank_eq, d₁.finrank_eq]
  let n := Module.finrank k (U.sectionsOf p (𝟙_ _)).H1 + 1
  obtain ⟨B, hb⟩ := exists_marked_multiple ε t n
  have pos : 0 < U.eulerNumber p (𝟙_ _) + n := by
    unfold Scheme.TwoAffineOpenCover.eulerNumber n
    omega
  obtain ⟨D, ⟨e⟩⟩ := exists_effectiveDifference B (inv.pullback φ.hom) U num pos
  obtain ⟨P, hp, hd⟩ := RelEffCartierDiv.exists_I_eq_prodKerGraph_of_isAlgClosed D
  refine ⟨List.ofFn fun i => (⟨P i, hp i⟩ : SchemeHomOver (𝟙 _) a), ⟨e.symm ≪≫ ?_⟩⟩
  change D.I.invModule ⊗ B.I.module ≅ _
  rw [hd, hb, sectionIdeal_basePoint ε]
  exact (nonempty_invModule_prodKerGraph_tensor_module_pow_iso_pointsSubBasepointModule ε P hp).some

theorem IsAlgEquivZero.exists_iso_pointsSubBasepointModule
    {k : Type u} [Field k] [IsAlgClosed k] {A : Scheme.{u}} {a : A ⟶ Spec (CommRingCat.of k)}
    [IsProper a] [SmoothOfRelativeDimension 1 a] [GeometricallyIntegral a]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) a)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData a ε, m₀ ≤ 𝔉.m) {L : A.Modules}
    (hL : Scheme.Modules.IsInvertible L) (h0 : IsAlgEquivZero a L) :
    ∃ Ps : List (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) a),
      Nonempty ((Scheme.Modules.pullback (pullback.fst a (𝟙 _))).obj L ≅ pointsSubBasepointModule
        (a := a) ε Ps) :=
  points_of_eulerNumber_eq ε (h𝔉 0).choose.twoAffineOpenCover hL
    (h0.eulerNumber_eq a _ hL)

end AlgebraicGeometry.RelPicard

end
