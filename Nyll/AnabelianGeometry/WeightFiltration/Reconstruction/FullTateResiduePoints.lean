/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.FrobeniusFixedTate
public import Nyll.GaloisCohomology.FieldTheory.FiniteFrobeniusFixed
public import Nyll.SchemeTheory.Morphisms.FiniteFieldPointPeriod
public import Nyll.ProCGroups.Abelian.FullTateFrobeniusTranslation

/-!
# Integral Tate input on actual residue points

The original group scheme can be defined over a ring R mapping to the
finite residue field. Its geometric residue points are periodic, and every
positive Frobenius power has a finite fixed subgroup. In particular these
actual point groups are torsion, also for nonproper groups.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw ProCGroups.FullTateModule

namespace AnabelianGeometry.WeightFiltration

universe u

variable {R : Type u} [CommRing R] (k Ω : Type u) [Field k] [Fintype k] [Field Ω]
variable [Algebra R k] [Algebra k Ω] [Algebra R Ω] [IsScalarTower R k Ω]
variable [Algebra.IsAlgebraic k Ω]
variable {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)}
variable (G : RelativeGroupLaw R f) (hc : G.IsCommutative)

local notation "σ" => FiniteField.frobeniusAlgEquivOfAlgebraic k Ω

/-- Arithmetic Frobenius on the scheme's original geometric residue points. -/
def residuePointFrobenius : AddMonoid.End (G.AlgPoints hc Ω) :=
  AlgPoints.actionHom ((σ).restrictScalars R)

/-- Powers act by the corresponding power of the original residue automorphism. -/
theorem residuePointFrobenius_pow (n : ℕ) :
    residuePointFrobenius k Ω G hc ^ n =
      AlgPoints.map ((σ ^ n).restrictScalars R).toAlgHom := by
  let r : (Ω ≃ₐ[k] Ω) →* (Ω ≃ₐ[R] Ω) :=
    { toFun := fun g => g.restrictScalars R
      map_one' := AlgEquiv.ext fun _ => rfl
      map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }
  change (AlgPoints.actionHom (L := G) (hc := hc) (r σ)) ^ n =
    AlgPoints.actionHom (r (σ ^ n))
  rw [map_pow, map_pow]

variable [LocallyOfFiniteType f]

/-- A positive Frobenius power has a finite kernel of Fⁿ − 1 on the
given group of actual geometric residue points. -/
theorem finite_residuePointFrobenius_ker [CompactSpace J] (n : ℕ) (hn : n ≠ 0) :
    Finite (frobeniusDifference (residuePointFrobenius k Ω G hc) n).ker := by
  let τ := (σ ^ n).restrictScalars R
  have : Finite {x : Ω // τ x = x} := FiniteField.finite_fixed_frobenius_pow k Ω n hn
  let H := (AlgPoints.map (L := G) (hc := hc) τ.toAlgHom).eqLocus
    (AddMonoidHom.id (G.AlgPoints hc Ω))
  have : Finite H := finite_fixed_algebraicPoints R Ω J f G hc τ
  let i : (frobeniusDifference (residuePointFrobenius k Ω G hc) n).ker → H := fun z =>
    ⟨z.val, by
      have h : (residuePointFrobenius k Ω G hc ^ n) z.val - z.val = 0 :=
        AddMonoidHom.mem_ker.mp z.property
      have he := DFunLike.congr_fun (residuePointFrobenius_pow k Ω G hc n) z.val
      exact he.symm.trans (sub_eq_zero.mp h)⟩
  exact Finite.of_injective i (fun _ _ h => Subtype.ext (congrArg (fun x : H => x.val) h))

variable [IsSeparated f]

/-- Pulling the original point to the special fibre gives a field of
definition, hence a positive Frobenius period. -/
theorem exists_residuePointFrobenius_period (x : G.AlgPoints hc Ω) :
    ∃ n : ℕ, n ≠ 0 ∧ (residuePointFrobenius k Ω G hc ^ n) x = x := by
  let b := Spec.algebraMap R k
  have hx : (AlgPoints.toPoint x).val ≫ f = Spec.algebraMap k Ω ≫ b := by
    rw [(AlgPoints.toPoint x).property, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact IsScalarTower.algebraMap_eq R k Ω
  let a := pullback.lift (AlgPoints.toPoint x).val (Spec.algebraMap k Ω) hx
  obtain ⟨n, hn, ha⟩ := exists_frobenius_period_of_algebraic_point k Ω
    (pullback.snd f b) a (pullback.lift_snd _ _ _)
  refine ⟨n, hn, ?_⟩
  rw [residuePointFrobenius_pow]
  apply AlgPoints.toPoint_injective
  apply Subtype.ext
  have h := congrArg (fun z => z ≫ pullback.fst f b) ha
  have he : a ≫ pullback.fst f b = (AlgPoints.toPoint x).val := pullback.lift_fst _ _ _
  rw [Category.assoc, he] at h
  exact h

omit [Fintype k] in
include k in
/-- Every geometric residue point is killed by a positive integer. -/
theorem exists_nsmul_residuePoint_eq_zero [Finite k] [CompactSpace J] (x : G.AlgPoints hc Ω) :
    ∃ m : ℕ+, (m : ℕ) • x = 0 := by
  let : Fintype k := Fintype.ofFinite k
  obtain ⟨n, hn, hx⟩ := exists_residuePointFrobenius_period k Ω G hc x
  let g := frobeniusDifference (residuePointFrobenius k Ω G hc) n
  have : Finite g.ker := finite_residuePointFrobenius_ker k Ω G hc n hn
  let y : g.ker := ⟨x, sub_eq_zero.mpr hx⟩
  exact ⟨kernelOrder g, congrArg Subtype.val (card_nsmul_eq_zero' (x := y))⟩

end AnabelianGeometry.WeightFiltration
