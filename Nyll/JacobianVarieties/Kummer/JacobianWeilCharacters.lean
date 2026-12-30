/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Torsion.TorsionAlgebraicPoints
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Pic0EquivPointsPicardRepresentability
public import Nyll.JacobianVarieties.Pic0.DivisorialWeilPairingDataAlgClosed
public import Nyll.JacobianVarieties.WeilPairing.Divisorial
public import Nyll.JacobianVarieties.Autoduality.Cohomology
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianUnitMonodromy
public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1Comparison
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Nyll.ProCGroups.Abelian.FullTateModule

/-! # Divisorial Weil characters of actual Jacobian multiplication covers

The actual multiplication-cover monodromy is evaluated by the divisorial Weil
pairing, in the torsion coordinates of the same Picard representative. These
continuous roots-of-unity characters define classes in actual derived etale H¹.
The construction does not identify their Abel--Jacobi pullbacks with Kummer
classes; that requires the separate geometric torsor comparison.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.RelPicard AlgebraicCurve
open NeronModelInfra GoodReductionJacobian EtaleFundamentalGroups.Cohomology
open GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication

namespace JacobianVarieties.Kummer

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

open JacobianVarieties.Picard.Proofs.Pic0PointsAbelJacobi.AlgebraicGeometry.RelPicard

attribute [local instance] IsCurveOver.toHasPrincipalDivisors

private def weilMonodromyCharacter
    {K F : Type u} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [HasPrincipalDivisors K F]
    {J : Scheme.{u}} {b : J ⟶ Spec (.of K)}
    [Smooth b] [IsProper b] [GeometricallyConnected b]
    (G : RelativeGroupLaw K b) (hc : G.IsCommutative) (n : ℕ+)
    (hn : IsUnit ((n : ℕ) : K))
    (τ : Pic0.torsion K F (n : ℕ) ≃+ ProCGroups.torsionLevel (G.AlgPoints hc K) n)
    (w : DivisorialWeilPairingData K F (n : ℕ)) (x : Pic0.torsion K F (n : ℕ)) :
    let : TopologicalSpace (rootsOfUnity (n : ℕ) K) := ⊥
    π₁ᵉᵗ((G.one (𝟙 (Spec (.of K)))).val) →ₜ* rootsOfUnity (n : ℕ) K := by
  let : TopologicalSpace (rootsOfUnity (n : ℕ) K) := ⊥
  let : TopologicalSpace (ProCGroups.torsionLevel (G.AlgPoints hc K) n) :=
    ProCGroups.FullTateModule.torsionLevelTopology (G.AlgPoints hc K) n
  have : DiscreteTopology (ProCGroups.torsionLevel (G.AlgPoints hc K) n) := ⟨rfl⟩
  let value (y : ProCGroups.torsionLevel (G.AlgPoints hc K) n) : rootsOfUnity (n : ℕ) K :=
    ⟨Units.mk0 (w.pair x (τ.symm y)) (w.pair_ne_zero x (τ.symm y)),
      (mem_rootsOfUnity' (n : ℕ) _).mpr
        (HomPic0Gm.apply_pow_eq_one (w.toChar x) (τ.symm y))⟩
  refine
    { toFun := fun g => value (monodromy G hc ⟨n, hn⟩ g)
      map_one' := ?_
      map_mul' := ?_
      continuous_toFun := (continuous_of_discreteTopology : Continuous value).comp
        (monodromy_continuous G hc ⟨n, hn⟩) }
  · apply Subtype.ext
    apply Units.ext
    change w.pair x (τ.symm (monodromy G hc ⟨n, hn⟩ 1)) = 1
    rw [monodromy_one, map_zero, w.pair_zero_right]
  · intro g h
    apply Subtype.ext
    apply Units.ext
    change w.pair x (τ.symm (monodromy G hc ⟨n, hn⟩ (g * h))) =
      w.pair x (τ.symm (monodromy G hc ⟨n, hn⟩ g)) *
        w.pair x (τ.symm (monodromy G hc ⟨n, hn⟩ h))
    rw [monodromy_mul, map_add, w.pair_add_right]

private def weilMonodromyHom
    {K F : Type u} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [HasPrincipalDivisors K F]
    {J : Scheme.{u}} {b : J ⟶ Spec (.of K)}
    [Smooth b] [IsProper b] [GeometricallyConnected b]
    (G : RelativeGroupLaw K b) (hc : G.IsCommutative) (n : ℕ+)
    (hn : IsUnit ((n : ℕ) : K))
    (τ : Pic0.torsion K F (n : ℕ) ≃+ ProCGroups.torsionLevel (G.AlgPoints hc K) n)
    (w : DivisorialWeilPairingData K F (n : ℕ)) :
    let : TopologicalSpace (rootsOfUnity (n : ℕ) K) := ⊥
    let : DiscreteTopology (rootsOfUnity (n : ℕ) K) := ⟨rfl⟩
    Pic0.torsion K F (n : ℕ) →+
      Additive (π₁ᵉᵗ((G.one (𝟙 (Spec (.of K)))).val) →ₜ* rootsOfUnity (n : ℕ) K) := by
  intro topology discrete
  refine
    { toFun := fun x => Additive.ofMul (weilMonodromyCharacter G hc n hn τ w x)
      map_zero' := ?_
      map_add' := ?_ }
  · apply ContinuousMonoidHom.ext
    intro g
    apply Subtype.ext
    apply Units.ext
    exact w.pair_zero_left (τ.symm (monodromy G hc ⟨n, hn⟩ g))
  · intro x y
    apply ContinuousMonoidHom.ext
    intro g
    apply Subtype.ext
    apply Units.ext
    exact w.pair_add_left x y (τ.symm (monodromy G hc ⟨n, hn⟩ g))

/-- The same actual Picard scheme carries derived H¹ classes whose characters
evaluate the actual multiplication-cover action by divisor evaluation. Neither
a perfect-pairing hypothesis nor a comparison with Abel--Jacobi pullback is an
input. -/
theorem exists_jacobian_weil_cohomology
    {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F] (M : CurveModel K F)
    (ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase)
    (D : RelativePic0Designation K M.toBase)
    (hD : RepresentsRelSubPic M.toBase ε (algEquivZeroCut M.toBase ε) D)
    [Smooth D.toBase] [IsProper D.toBase] [GeometricallyConnected D.toBase]
    (aj : SchemeHomOver M.toBase D.toBase)
    (hclass : ∀ (L : Type u) [Field L] (t : Spec (.of L) ⟶ Spec (.of K))
      (x : SchemeHomOver t M.toBase),
      Nonempty ((hD.poincare.pullbackAlong
        ⟨x.val ≫ aj.val, (Category.assoc _ _ _).trans
          ((congrArg (x.val ≫ ·) aj.property).trans x.property)⟩).L ≅
        (RelEffCartierDiv.ofPoint M.toBase x.val x.property).lineBundle ⊗
          (RelEffCartierDiv.ofPoint M.toBase (t ≫ ε.val)
            ((Category.assoc _ _ _).trans
              ((congrArg (t ≫ ·) ε.property).trans (Category.comp_id t)))).idealModule))
    (n : ℕ+) (hn : IsUnit ((n : ℕ) : K)) :
    let G := RepresentsRelSubPic.relativeGroupLaw
      (P := algEquivZeroGroupCut M.toBase ε) hD
    let hc : G.IsCommutative := RepresentsRelSubPic.relativeGroupLaw_isCommutative
      (P := algEquivZeroGroupCut M.toBase ε) hD
    let : TopologicalSpace (rootsOfUnity (n : ℕ) K) := ⊥
    let : DiscreteTopology (rootsOfUnity (n : ℕ) K) := ⟨rfl⟩
    let A := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K))
    let : TopologicalSpace (Multiplicative A) := ⊥
    let : DiscreteTopology (Multiplicative A) := ⟨rfl⟩
    let : ConnectedSpace D.P := GeometricallyConnected.connectedSpace D.toBase D.toBase.isOpenMap
    ∃ e : Pic0 K F ≃+ G.AlgPoints hc K,
      (∀ x : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase,
        ∃ Dv : Divisor.degZero (K := K) (F := F),
          (Dv : Divisor K F) = Finsupp.single (M.pointEquivPlace x) 1 -
            Finsupp.single (M.pointEquivPlace ε) 1 ∧
          (RelativeGroupLaw.AlgPoints.toPoint (e (Pic0.mk Dv))).val = x.val ≫ aj.val) ∧
      ∃ τ : Pic0.torsion K F (n : ℕ) ≃+ ProCGroups.torsionLevel (G.AlgPoints hc K) n,
        (∀ x, (τ x).val = e x.val) ∧
        (∀ x, (G.torsionLevelEquivSchemeKerPoints hc n (τ x)).val ≫
          pullback.fst (G.schemeNsmul (n : ℕ)) (G.one (𝟙 (Spec (.of K)))).val =
            (RelativeGroupLaw.AlgPoints.toPoint (e x.val)).val) ∧
        ∃ w : DivisorialWeilPairingData K F (n : ℕ),
          ∃ ν : Pic0.torsion K F (n : ℕ) →+
              Sheaf.H.{u} ((constantSheaf D.P.smallEtaleTopology AddCommGrpCat.{u}).obj A) 1,
            ∀ (x : Pic0.torsion K F (n : ℕ))
              (g : π₁ᵉᵗ((G.one (𝟙 (Spec (.of K)))).val)),
              ((finiteH1CharacterEquiv A (G.one (𝟙 (Spec (.of K)))).val (ν x)).toMul g :
                rootsOfUnity (n : ℕ) K).val.val =
                  w.pair x (τ.symm (monodromy G hc ⟨n, hn⟩ g)) := by
  intro G hc htop hdiscrete A hAtop hAdiscrete hconnected
  have : Algebra.EssFiniteType K F :=
    DictGlue.essFiniteType_of_curveModel M
  obtain ⟨z, hz, hfin, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  obtain ⟨w⟩ := Pic0.nonempty_divisorialWeilPairingData_of_isAlgClosed K F
    ⟨z, hz, hfin⟩ (n : ℕ)
  obtain ⟨e, hpoint, htorsion⟩ :=
    JacobianVarieties.Picard.exists_pic0_addEquiv_algPoints_of_abelJacobi M ε D hD aj hclass
  obtain ⟨τ, hτ, hker⟩ := htorsion n
  let κ : Pic0.torsion K F (n : ℕ) →+
      Additive (π₁ᵉᵗ((G.one (𝟙 (Spec (.of K)))).val) →ₜ* Multiplicative A) :=
    weilMonodromyHom G hc n hn τ w
  let ν := (finiteH1CharacterEquiv A (G.one (𝟙 (Spec (.of K)))).val).symm.toAddMonoidHom.comp κ
  refine ⟨e, hpoint, τ, hτ, hker, w, ν, ?_⟩
  intro x g
  change ((finiteH1CharacterEquiv A (G.one (𝟙 (Spec (.of K)))).val
    ((finiteH1CharacterEquiv A (G.one (𝟙 (Spec (.of K)))).val).symm (κ x))).toMul g :
      rootsOfUnity (n : ℕ) K).val.val = _
  rw [AddEquiv.apply_symm_apply]
  rfl

end JacobianVarieties.Kummer
