/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.Etale.IndEtaleFibres
import StacksFrontier.RingTheory.FormalFibres.HenselizationShared
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkGenericIntegral
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber

/-!
# Actual geometric fibers of the pointed étale stalk

The Stacks filtered-colimit theorems give reducedness and dimension
zero over any field.
This also shows that every point over the closed point after local base
change is closed, by the order correspondence for primes in a fiber.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace EtaleFundamentalGroups.StrictHenselian

universe u

/-- The actual tensor product has the filtered étale presentation used
in the Stacks fiber theorems. -/
theorem geometricStalk_tensor_filteredColimitEtale
    {R Ω : Type u} [CommRing R] [Field Ω]
    (φ : R →+* Ω) (T : Type u) [CommRing T] [Algebra R T] :
    let H := geometricStalk (Spec.map (CommRingCat.ofHom φ))
    let : Algebra R H := (geometricStalkStructureMap φ).toAlgebra
    IsFilteredColimitEtale.{u, u, u, u} T (T ⊗[R] H) := by
  intro H actualStructureAlgebra
  exact Stacks.Henselization.Shared.isFilteredColimitEtale_of_ind T _
    (geometricStalk_tensor_ind_etale φ T)

/-- The original structure map to the actual geometric stalk has reduced
geometric fibers at every original base prime. -/
theorem geometricStalkStructureMap_isGeometricallyReduced
    {R Ω : Type u} [CommRing R] [Field Ω] (φ : R →+* Ω) :
    let H := geometricStalk (Spec.map (CommRingCat.ofHom φ))
    let : Algebra R H := (geometricStalkStructureMap φ).toAlgebra
    Algebra.IsGeometricallyReduced R H := by
  intro H actualStructureAlgebra
  constructor
  intro p hp
  exact (geometricStalk_tensor_filteredColimitEtale φ (AlgebraicClosure p.ResidueField)).isReduced

/-- Every point of the closed fiber of a base-changed actual geometric
stalk over a local ring is a closed point. -/
theorem geometricStalk_tensor_isMaximal_of_liesOver
    {R Ω T : Type u} [CommRing R] [Field Ω] [CommRing T] [Algebra R T]
    [IsLocalRing T]
    (φ : R →+* Ω) :
    let H := geometricStalk (Spec.map (CommRingCat.ofHom φ))
    let : Algebra R H := (geometricStalkStructureMap φ).toAlgebra
    ∀ (q : Ideal (T ⊗[R] H)) [q.IsPrime]
      [q.LiesOver (IsLocalRing.maximalIdeal T)], q.IsMaximal := by
  intro H hH q hq hqover
  let B := T ⊗[R] H
  obtain ⟨M, hM, hqM⟩ := Ideal.exists_le_maximal q hq.ne_top
  have : M.IsMaximal := hM
  have : M.LiesOver (IsLocalRing.maximalIdeal T) := by
    constructor
    apply (IsLocalRing.maximalIdeal.isMaximal T).eq_of_le
      (Ideal.comap_isPrime M (algebraMap T B)).ne_top
    rw [q.over_def (IsLocalRing.maximalIdeal T)]
    exact Ideal.comap_mono hqM
  let p := IsLocalRing.maximalIdeal T
  have : Ring.KrullDimLE 0 (p.Fiber B) :=
    ((geometricStalk_tensor_filteredColimitEtale φ T).baseChange p.ResidueField).krullDimLE_zero
  let e := PrimeSpectrum.primesOverOrderIsoFiber T B p
  let x : p.primesOver B := ⟨q, hq, hqover⟩
  let y : p.primesOver B := ⟨M, hM.isPrime, inferInstance⟩
  have hx : (e x).asIdeal.IsMaximal := (e x).isPrime.isMaximal'
  have hle : e x ≤ e y := e.monotone (show x ≤ y from hqM)
  have hxy : e x = e y := PrimeSpectrum.ext (hx.eq_of_le (e y).isPrime.ne_top hle)
  have heq : q = M := congrArg Subtype.val (e.injective hxy)
  exact heq.symm ▸ hM

end EtaleFundamentalGroups.StrictHenselian
