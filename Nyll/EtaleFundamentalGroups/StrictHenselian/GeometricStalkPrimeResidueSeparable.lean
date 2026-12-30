/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkGeometricFibers
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.FieldTheory.SeparableDegree
import StacksFrontier.AlgebraicGeometry.Morphisms.WeaklyEtale.IndEtale
import StacksFrontier.RingTheory.WeaklyEtale.ResidueField

/-!
# Separable residue extensions at all actual henselization primes

Field-valued images factor through maximal quotients of the field
fiber. Stacks gives separability for these quotients and for the actual
residue extensions of weakly étale algebras at arbitrary primes.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct nonZeroDivisors

namespace EtaleFundamentalGroups.StrictHenselian

universe u

private theorem isSeparable_apply_of_filteredColimitEtale
    {K A L : Type u} [Field K] [CommRing A] [Field L] [Algebra K A] [Algebra K L]
    (h : IsFilteredColimitEtale.{u, u, u, u} K A) (δ : A →ₐ[K] L) (a : A) :
    IsSeparable K (δ a) := by
  have : Ring.KrullDimLE 0 A := h.krullDimLE_zero
  let I := RingHom.ker δ.toRingHom
  have : I.IsMaximal := (RingHom.ker_isPrime δ.toRingHom).isMaximal'
  have : Algebra.IsSeparable K (A ⧸ I) := h.isSeparable_quotient I
  have ha := Algebra.IsSeparable.isSeparable K (Ideal.Quotient.mk I a)
  rw [← Ideal.kerLiftAlg_mk δ a]
  exact ha.map (Ideal.kerLiftAlg δ) (Ideal.kerLiftAlg_injective δ)

/-- Any field-valued image of the actual stalk is elementwise separable
over an intermediate coefficient field. -/
theorem geometricStalk_fieldImage_isSeparable
    {R Ω K L : Type u} [CommRing R] [Field Ω] [Field K] [Field L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    (φ : R →+* Ω) :
    let H := geometricStalk (Spec.map (CommRingCat.ofHom φ))
    let : Algebra R H := (geometricStalkStructureMap φ).toAlgebra
    ∀ (g : H →ₐ[R] L) (a : H), IsSeparable K (g a) := by
  intro H actualStructureAlgebra g a
  simpa only [AlgHom.liftEquiv_tmul, one_smul] using
    isSeparable_apply_of_filteredColimitEtale (geometricStalk_tensor_filteredColimitEtale φ K)
      (AlgHom.liftEquiv R K H L g) (1 ⊗ₜ[R] a)

/-- The actual residue map at any prime of the geometric stalk is a
separable algebraic field extension of the residue field of its literal
contraction to the original ring. -/
theorem geometricStalk_primeResidue_isSeparable
    {R Ω : Type u} [CommRing R] [Field Ω] (φ : R →+* Ω) :
    let H := geometricStalk (Spec.map (CommRingCat.ofHom φ))
    let : Algebra R H := (geometricStalkStructureMap φ).toAlgebra
    ∀ (q : Ideal H) [q.IsPrime],
      let p := q.comap (geometricStalkStructureMap φ)
      let : Algebra p.ResidueField q.ResidueField :=
        (Ideal.ResidueField.map p q (geometricStalkStructureMap φ) rfl).toAlgebra
      Algebra.IsSeparable p.ResidueField q.ResidueField := by
  intro H actualStructureAlgebra q hq p actualResidueAlgebra
  have hw : Algebra.WeaklyEtale R H :=
    Algebra.weaklyEtale_of_ind_etale (StacksDraft.indEtale_iff.mpr (geometricStalk_ind_etale φ))
  exact (isSeparable_and_isAlgebraic_residueField_of_weaklyEtale R H hw p q rfl).1

/-- The actual local structure map to the geometric stalk induces a separable
extension of residue fields, even when the chosen geometric field contains
inseparable elements over the base residue field. -/
theorem geometricStalk_residue_isSeparable
    (R Ω : Type u) [CommRing R] [IsLocalRing R] [Field Ω]
    (φ : R →+* Ω) [IsLocalHom φ] :
    let : Algebra R (geometricStalk (Spec.map (CommRingCat.ofHom φ))) :=
      (geometricStalkStructureMap φ).toAlgebra
    let : IsLocalHom (algebraMap R (geometricStalk (Spec.map (CommRingCat.ofHom φ)))) := by
      change IsLocalHom (geometricStalkStructureMap φ)
      exact geometricStalkStructureMap_isLocalHom φ
    Algebra.IsSeparable (IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField (geometricStalk (Spec.map (CommRingCat.ofHom φ)))) := by
  intro actualStructureAlgebra actualStructureLocal
  let s := Spec.map (CommRingCat.ofHom φ)
  let H := geometricStalk s
  constructor
  intro x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := H) x
  exact geometricStalk_fieldImage_isSeparable
    (K := IsLocalRing.ResidueField R) φ
    (IsScalarTower.toAlgHom R H (IsLocalRing.ResidueField H)) a

end EtaleFundamentalGroups.StrictHenselian
