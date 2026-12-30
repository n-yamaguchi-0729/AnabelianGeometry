/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.NativeSourceAbelianComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGaloisNaturality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Galois.AbsoluteNormCoordinates
public import Nyll.GaloisCohomology.Topology.SeparableGaloisMap

/-! # Naturality of the abelian Galois map at a supplied geometric point -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ProCGroups.Abelian
open LocalClassFieldTheory FunctionField

namespace AlgebraicGeometry.FiniteEtale

/-- Equality transport of an actual pointed group map is conjugation by
its equality-induced fiber isomorphism. -/
private theorem coverSourcePointedHom_eq_conjAut
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω]
    (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y)
    (h : x ≫ f = y) (a : π₁ᵉᵗ(x)) :
    pointedFundamentalGroupHom f x y h a =
      CategoryTheory.PreGaloisCategory.continuousConjAut
        (eqToIso (congrArg fiber h)) (fundamentalGroupHom f x a) := by
  subst y
  rfl

section NativeNorm

variable {K L Ω : Type u} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  [IsSepClosure K Ω] [IsSepClosure L Ω] [IsSepClosed Ω]
  {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  (f : Y ⟶ X) (p : Spec (.of K) ⟶ X) (q : Spec (.of L) ⟶ Y)
  (eK : SeparableClosure K ≃ₐ[K] Ω) (eL : SeparableClosure L ≃ₐ[L] Ω)

/-- Original native absolute restriction is the actual pointed covering
inclusion after abelianization. The proof uses the chosen closure lift
behind that restriction; independence of the supplied closure comparison
then gives the equality for the original, unchanged generic sources. -/
theorem nativeSourceAbelianHomOfClosure_naturality
    (hpoint : (ξ L Ω ≫ q) ≫ f = ξ K Ω ≫ p)
    (z : localAbsoluteAbelianProfinite L) :
    TopologicalAbelianization.map
        (pointedFundamentalGroupHom f (ξ L Ω ≫ q) (ξ K Ω ≫ p) hpoint)
        (nativeSourceAbelianHomOfClosure q eL z) =
      nativeSourceAbelianHomOfClosure p eK
        (nativeAbsoluteAbelianMap (algebraMap K L) z) := by
  let : Algebra K (SeparableClosure L) :=
    ((algebraMap L (SeparableClosure L)).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L (SeparableClosure L) := IsScalarTower.of_algebraMap_eq' rfl
  let i : SeparableClosure K →ₐ[K] SeparableClosure L :=
    { toRingHom := Field.absoluteGaloisGroup.separableClosureLift (algebraMap K L)
      commutes' := fun x =>
        Field.absoluteGaloisGroup.separableClosureLift_algebraMap (algebraMap K L) x }
  let j : SeparableClosure K →ₐ[K] Ω := (eL.restrictScalars K).toAlgHom.comp i
  let eK' : SeparableClosure K ≃ₐ[K] Ω := AlgEquiv.ofBijective j
    (Normal.toIsAlgebraic.algHom_bijective₂ j eK.symm.toAlgHom).1
  have hconj (σ : Gal(SeparableClosure L/L)) :
      AlgEquiv.autCongr eK' (Field.absoluteGaloisGroup.separableMap (algebraMap K L) σ) =
        (AlgEquiv.autCongr eL σ).restrictScalars K := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨s, rfl⟩ := eK'.surjective x
    change eK' (Field.absoluteGaloisGroup.separableMap (algebraMap K L) σ
        (eK'.symm (eK' s))) = eL (σ (eL.symm (eK' s)))
    rw [eK'.symm_apply_apply]
    change eL (i (Field.absoluteGaloisGroup.separableMap (algebraMap K L) σ s)) =
      eL (σ (eL.symm (eL (i s))))
    rw [eL.symm_apply_apply]
    exact congrArg eL
      (Field.absoluteGaloisGroup.separableMap_commutes (algebraMap K L) σ s)
  rw [nativeSourceAbelianHomOfClosure_eq p eK eK']
  obtain ⟨σ, rfl⟩ := TopologicalAbelianization.surjective_mk Gal(SeparableClosure L/L) z
  have hmap :
      nativeAbsoluteAbelianMap (algebraMap K L)
          (TopologicalAbelianization.mk Gal(SeparableClosure L/L) σ) =
        TopologicalAbelianization.mk Gal(SeparableClosure K/K)
          (Field.absoluteGaloisGroup.separableMap (algebraMap K L) σ) :=
    nativeAbsoluteAbelianMap_mk (algebraMap K L) σ
  rw [nativeSourceAbelianHomOfClosure_mk, TopologicalAbelianization.map_apply_mk,
    hmap, nativeSourceAbelianHomOfClosure_mk, hconj]
  apply congrArg (TopologicalAbelianization.mk π₁ᵉᵗ(ξ K Ω ≫ p))
  exact (coverSourcePointedHom_eq_conjAut f (ξ L Ω ≫ q) (ξ K Ω ≫ p) hpoint _).trans
    (fieldSourceAbsoluteGaloisHom_naturality K L Ω f q p hpoint (AlgEquiv.autCongr eL σ))

/-- The same native norm square at explicitly supplied original points,
using only their proved equalities with the actual generic sources. -/
theorem nativeSourceAbelianHomOfClosure_naturality_at
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y)
    (hp : ξ K Ω ≫ p = x) (hq : ξ L Ω ≫ q = y) (hxy : y ≫ f = x)
    (z : localAbsoluteAbelianProfinite L) :
    TopologicalAbelianization.map (pointedFundamentalGroupHom f y x hxy)
        (hq ▸ nativeSourceAbelianHomOfClosure q eL z) =
      (hp ▸ nativeSourceAbelianHomOfClosure p eK
        (nativeAbsoluteAbelianMap (algebraMap K L) z)) := by
  subst x
  subst y
  exact nativeSourceAbelianHomOfClosure_naturality f p q eK eL hxy z

end NativeNorm

end AlgebraicGeometry.FiniteEtale
