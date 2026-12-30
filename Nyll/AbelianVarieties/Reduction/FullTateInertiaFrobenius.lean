/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Reduction.FullTateInertiaReduction

/-!
# Frobenius compatibility of the full integral inertia comparison

Every decomposition element acts on the integral lifts of torsion points.
Reducing the lifts intertwines its generic action with its original residue
action. This applies to any lift of arithmetic Frobenius.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra ProCGroups
open ProCGroups.FullTateModule

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

variable (R K : Type u) [CommRing R] [Field K] [Algebra R K]
variable {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower R K Ω]
variable (V : ValuationSubring Ω) [Algebra R V] [IsScalarTower R V Ω]

local notation "κ" => IsLocalRing.ResidueField V

private def decompositionIntegralHom (d : V.decompositionSubgroup K) : V →ₐ[R] V where
  toRingHom := MulSemiringAction.toRingHom (V.decompositionSubgroup K) V d
  commutes' r := by
    apply Subtype.ext
    change (d : Ω ≃ₐ[K] Ω) (algebraMap V Ω (algebraMap R V r)) =
      algebraMap V Ω (algebraMap R V r)
    rw [← IsScalarTower.algebraMap_apply R V Ω, IsScalarTower.algebraMap_apply R K Ω]
    exact (d : Ω ≃ₐ[K] Ω).commutes (algebraMap R K r)

variable [Algebra R (IsLocalRing.ResidueField V)] [IsScalarTower R V (IsLocalRing.ResidueField V)]

/-- The actual residue action of a decomposition element as a homomorphism
of algebras over the original base. -/
def decompositionResidueHom (d : V.decompositionSubgroup K) : κ →ₐ[R] κ where
  toRingHom := MulSemiringAction.toRingHom (V.decompositionSubgroup K) κ d
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply R V κ]
    change d • IsLocalRing.residue V (algebraMap R V r) = IsLocalRing.residue V (algebraMap R V r)
    rw [← IsLocalRing.ResidueField.residue_smul]
    exact congrArg (IsLocalRing.residue V) ((decompositionIntegralHom R K V d).commutes r)

variable {R} [IsDomain R] [IsDiscreteValuationRing R] [CharZero R] [IsFractionRing R K]
variable [CharZero Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] [IsLocalHom (algebraMap R V)]
variable {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
variable {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)}
variable (G : RelativeGroupLaw R f) (hc : G.IsCommutative)
variable (hm : ∀ n : ℕ+, IsFinite (G.schemeNsmul n) ∧ Flat (G.schemeNsmul n) ∧
  Surjective (G.schemeNsmul n))
variable (hp : p ≠ 2) (hun : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)})

local notation "M" => G.AlgPoints hc Ω
local notation "N" => G.AlgPoints hc κ

/-- The canonical continuous equivalence induced by reduction at every
torsion level, with the full closed inertia-difference subgroup. -/
def fullTateInertiaEquiv :
    FullTateModule M ⧸ fullTateInertiaDifferences G hc K V ≃ₜ+ FullTateModule N :=
  (G.exists_fullTateInertiaEquiv_of_finiteFlat hc K V hm hp hun).choose

/-- Every projected value of the continuous equivalence is the original
residue of its integral lift in the multiplication kernel. -/
theorem fullTateInertiaEquiv_mk_projection (x : FullTateModule M) (n : ℕ+) :
    ∃ z : torsionLevel (G.AlgPoints hc V) n,
      torsionLevelMap (AlgPoints.map (IsScalarTower.toAlgHom R V Ω)) n z = projection M n x ∧
      projection N n (fullTateInertiaEquiv K V G hc hm hp hun (QuotientAddGroup.mk' _ x)) =
        torsionLevelMap (AlgPoints.map (IsScalarTower.toAlgHom R V κ)) n z :=
  (G.exists_fullTateInertiaEquiv_of_finiteFlat hc K V hm hp hun).choose_spec x n

/-- The full integral comparison intertwines each decomposition element
with its action on the special fibre, hence in particular every Frobenius lift. -/
theorem fullTateInertiaEquiv_decomposition (d : V.decompositionSubgroup K)
    (x : FullTateModule M) :
    let e := fullTateInertiaEquiv K V G hc hm hp hun
    let q := QuotientAddGroup.mk' (fullTateInertiaDifferences G hc K V)
    e (q (FullTateModule.map (AlgPoints.map
        ((d : Ω ≃ₐ[K] Ω).restrictScalars R).toAlgHom) x)) =
      FullTateModule.map (AlgPoints.map (decompositionResidueHom R K V d)) (e (q x)) := by
  intro e q
  let σ := ((d : Ω ≃ₐ[K] Ω).restrictScalars R).toAlgHom
  let τ := decompositionResidueHom R K V d
  let a := decompositionIntegralHom R K V d
  let i := IsScalarTower.toAlgHom R V Ω
  let r := IsScalarTower.toAlgHom R V κ
  have hi : σ.comp i = i.comp a := AlgHom.ext fun _ => rfl
  have hr : r.comp a = τ.comp r := by
    apply AlgHom.ext
    intro z
    change IsLocalRing.residue V (d • z) = d • IsLocalRing.residue V z
    rw [IsLocalRing.ResidueField.residue_smul]
  let y := FullTateModule.map (AlgPoints.map σ) x
  apply FullTateModule.ext
  intro n
  obtain ⟨z, hz, hz'⟩ := fullTateInertiaEquiv_mk_projection K V G hc hm hp hun x n
  obtain ⟨u, hu, hu'⟩ := fullTateInertiaEquiv_mk_projection K V G hc hm hp hun y n
  have : IsFinite (G.schemeKerStr n) := MorphismProperty.of_isPullback (P := @IsFinite)
    (G.endKer_cartesian (G.nsmul f n idPoint)) (hm n).1
  have hzu : u = torsionLevelMap (AlgPoints.map a) n z := by
    apply (torsionLevelMap_valuation_bijective V G hc n).injective
    rw [hu]
    apply Subtype.ext
    change AlgPoints.map σ (projection M n x).val =
      AlgPoints.map i (AlgPoints.map a z.val)
    rw [← hz]
    change AlgPoints.map σ (AlgPoints.map i z.val) = AlgPoints.map i (AlgPoints.map a z.val)
    rw [← AddMonoidHom.comp_apply, ← AlgPoints.map_comp, hi, AlgPoints.map_comp,
      AddMonoidHom.comp_apply]
  rw [evaluation_map]
  change (projection N n (e (q y))).val = AlgPoints.map τ (projection N n (e (q x))).val
  rw [hu', hz', hzu]
  change AlgPoints.map r (AlgPoints.map a z.val) = AlgPoints.map τ (AlgPoints.map r z.val)
  rw [← AddMonoidHom.comp_apply, ← AlgPoints.map_comp, hr, AlgPoints.map_comp,
    AddMonoidHom.comp_apply]

end GoodReductionJacobian.RelativeGroupLaw
