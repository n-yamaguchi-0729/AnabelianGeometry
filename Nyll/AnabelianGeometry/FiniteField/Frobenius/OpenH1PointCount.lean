/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import Mathlib.SetTheory.Cardinal.NatCard
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RationalPointsDegreeOne
public import Nyll.AnabelianGeometry.FiniteField.Frobenius.ProperH1OpenImmersion
public import Nyll.AnabelianGeometry.FiniteField.PointCount
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Nyll.EtaleCohomology.Frobenius.ScalarPowerRanges
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-!
# Rational points of compactifications from open H¹

An equivariant comparison of the actual open H¹ spaces preserves the proper
images recognized by geometric Frobenius. Restricting to those images compares
the compactifications and hence their rational-point existence. The original
open immersions determine all pullbacks; no weight or proper-image comparison
is an additional input.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open AlgebraicGeometry CategoryTheory Limits EtaleCohomology.Classical NeronModelInfra
open EtaleCohomology (finiteFieldFrobeniusRationalEllAdicCohomology)

namespace AnabelianGeometry.FiniteField

private theorem restrict_equivariant_injective_maps
    {R V W C D : Type*} [Field R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (P : C →ₗ[R] V) (Q : D →ₗ[R] W)
    (hP : Function.Injective P) (hQ : Function.Injective Q)
    (F : Module.End R V) (G : Module.End R W)
    (A : Module.End R C) (B : Module.End R D)
    (hPA : F.comp P = P.comp A) (hQB : G.comp Q = Q.comp B)
    (E : W ≃ₗ[R] V) (hE : ∀ w, E (G w) = F (E w)) (q : R)
    (hcoreP : LinearMap.range P = LinearMap.scalarPowerCore F q)
    (hcoreQ : LinearMap.range Q = LinearMap.scalarPowerCore G q) :
    ∃ e : D ≃ₗ[R] C, ∀ d, e (B d) = A (e d) := by
  have himage : (LinearMap.range Q).map E.toLinearMap = LinearMap.range P :=
    (congrArg (fun S : Submodule R W => S.map E.toLinearMap) hcoreQ).trans
      ((LinearMap.scalarPowerCore_map_eq G F E hE q).trans hcoreP.symm)
  let eP := LinearEquiv.ofInjective P hP
  let eQ := LinearEquiv.ofInjective Q hQ
  let eImage := E.ofSubmodules (LinearMap.range Q) (LinearMap.range P) himage
  let e := eQ.trans (eImage.trans eP.symm)
  have he (d : D) : P (e d) = E (Q d) :=
    congrArg Subtype.val (eP.apply_symm_apply (eImage (eQ d)))
  refine ⟨e, fun d => hP ?_⟩
  have hPAd := LinearMap.congr_fun hPA (e d)
  have hQBd := LinearMap.congr_fun hQB d
  change F (P (e d)) = P (A (e d)) at hPAd
  change G (Q d) = Q (B d) at hQBd
  rw [he, ← hQBd, hE, ← he]
  exact hPAd

variable (k L : Type uGeom) [Field k] [Fintype k] [Field L] [IsAlgClosed L]
  [Algebra k L] [Algebra.IsAlgebraic k L]
  {UX UY CX CY : Scheme.{uGeom}}
  [UX.Over (Spec (.of k))] [UY.Over (Spec (.of k))]
  [CX.Over (Spec (.of k))] [CY.Over (Spec (.of k))]
  [IsProper (CX ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (CX ↘ Spec (.of k))]
  [GeometricallyIntegral (CX ↘ Spec (.of k))]
  [IsProper (CY ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (CY ↘ Spec (.of k))]
  [GeometricallyIntegral (CY ↘ Spec (.of k))]
  [ConnectedSpace ↑(pullback (Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (UX ↘ Spec (.of k)))]
  [ConnectedSpace ↑(pullback (Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (UY ↘ Spec (.of k)))]
  [CompactSpace ↑(pullback (Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (UX ↘ Spec (.of k)))]
  [CompactSpace ↑(pullback (Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (UY ↘ Spec (.of k)))]

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k L))
local notation "fX" => (UX ↘ Spec (CommRingCat.of k))
local notation "fY" => (UY ↘ Spec (CommRingCat.of k))
local notation "cX" => (CX ↘ Spec (CommRingCat.of k))
local notation "cY" => (CY ↘ Spec (CommRingCat.of k))

/-- An actual Frobenius-equivariant comparison of open H¹ preserves rational
point counts on their smooth proper geometrically integral compactifications. -/
theorem rationalPointCount_eq_of_openH1_equivariant
    (iX : UX ⟶ CX) (iY : UY ⟶ CY) [IsOpenImmersion iX] [IsOpenImmersion iY]
    (hiX : iX ≫ cX = fX) (hiY : iY ≫ cY = fY)
    (p : ℕ+) [Fact (p : ℕ).Prime] (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)
    (E : rationalEllAdicCohomology (p : ℕ) (pullback fY b) 1 ≃ₗ[ℚ_[p]]
      rationalEllAdicCohomology (p : ℕ) (pullback fX b) 1)
    (hE : ∀ a, E (finiteFieldFrobeniusRationalEllAdicCohomology k L UY (p : ℕ) 1 a) =
      finiteFieldFrobeniusRationalEllAdicCohomology k L UX (p : ℕ) 1 (E a)) :
    Nat.card (SchemeHomOver (𝟙 (Spec (.of k))) cX) =
      Nat.card (SchemeHomOver (𝟙 (Spec (.of k))) cY) := by
  let jX : pullback fX b ⟶ pullback cX b :=
    pullback.lift (pullback.fst fX b ≫ iX) (pullback.snd fX b)
      (by rw [Category.assoc, hiX]; exact pullback.condition)
  let jY : pullback fY b ⟶ pullback cY b :=
    pullback.lift (pullback.fst fY b ≫ iY) (pullback.snd fY b)
      (by rw [Category.assoc, hiY]; exact pullback.condition)
  have hjXfst : jX ≫ pullback.fst cX b = pullback.fst fX b ≫ iX :=
    pullback.lift_fst _ _ _
  have hjXsnd : jX ≫ pullback.snd cX b = pullback.snd fX b :=
    pullback.lift_snd _ _ _
  have hjYfst : jY ≫ pullback.fst cY b = pullback.fst fY b ≫ iY :=
    pullback.lift_fst _ _ _
  have hjYsnd : jY ≫ pullback.snd cY b = pullback.snd fY b :=
    pullback.lift_snd _ _ _
  have hpk : IsUnit ((p : ℕ) : k) :=
    isUnit_iff_ne_zero.mpr (CharP.cast_ne_zero_of_ne_of_prime k (Fact.out : (p : ℕ).Prime)
      hpq.symm)
  have hpL : IsUnit ((p : ℕ) : L) := by
    simpa only [map_natCast] using hpk.map (algebraMap k L)
  obtain ⟨hcoreX, hPX, hcommX⟩ :=
    properH1_openImmersion_image_and_injective k L iX hiX jX hjXfst hjXsnd p hpL
  obtain ⟨hcoreY, hPY, hcommY⟩ :=
    properH1_openImmersion_image_and_injective k L iY hiY jY hjYfst hjYsnd p hpL
  obtain ⟨EC, hEC⟩ := restrict_equivariant_injective_maps
    (rationalEllAdicCohomologyPullback (p : ℕ) jX 1)
    (rationalEllAdicCohomologyPullback (p : ℕ) jY 1)
    hPX hPY (finiteFieldFrobeniusRationalEllAdicCohomology k L UX (p : ℕ) 1)
    (finiteFieldFrobeniusRationalEllAdicCohomology k L UY (p : ℕ) 1)
    (finiteFieldFrobeniusRationalEllAdicCohomology k L CX (p : ℕ) 1)
    (finiteFieldFrobeniusRationalEllAdicCohomology k L CY (p : ℕ) 1)
    hcommX hcommY E hE (Fintype.card k : ℚ_[p]) hcoreX hcoreY
  have : GeometricallyConnected cX :=
    AlgebraicGeometry.geometricallyConnected_of_geometricallyIrreducible cX
  have : GeometricallyConnected cY :=
    AlgebraicGeometry.geometricallyConnected_of_geometricallyIrreducible cY
  exact (rationalPointCount_eq_of_equivariant k L (p : ℕ) q CY CX hpq EC hEC).symm

/-- An actual Frobenius-equivariant comparison of open H¹ preserves rational
point existence on their smooth proper geometrically integral compactifications. -/
theorem nonempty_rationalPoints_iff_of_openH1_equivariant
    (iX : UX ⟶ CX) (iY : UY ⟶ CY) [IsOpenImmersion iX] [IsOpenImmersion iY]
    (hiX : iX ≫ cX = fX) (hiY : iY ≫ cY = fY)
    (p : ℕ+) [Fact (p : ℕ).Prime] (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)
    (E : rationalEllAdicCohomology (p : ℕ) (pullback fY b) 1 ≃ₗ[ℚ_[p]]
      rationalEllAdicCohomology (p : ℕ) (pullback fX b) 1)
    (hE : ∀ a, E (finiteFieldFrobeniusRationalEllAdicCohomology k L UY (p : ℕ) 1 a) =
      finiteFieldFrobeniusRationalEllAdicCohomology k L UX (p : ℕ) 1 (E a)) :
    Nonempty (SchemeHomOver (𝟙 (Spec (.of k))) cX) ↔
      Nonempty (SchemeHomOver (𝟙 (Spec (.of k))) cY) := by
  have hcard := rationalPointCount_eq_of_openH1_equivariant k L
    iX iY hiX hiY p q hpq E hE
  have : Finite (SchemeHomOver (𝟙 (Spec (.of k))) cX) :=
    Stacks.EtaleCohomology.finite_rationalPoints cX
  have : Finite (SchemeHomOver (𝟙 (Spec (.of k))) cY) :=
    Stacks.EtaleCohomology.finite_rationalPoints cY
  rw [← Finite.card_pos_iff, ← Finite.card_pos_iff, hcard]

end AnabelianGeometry.FiniteField
