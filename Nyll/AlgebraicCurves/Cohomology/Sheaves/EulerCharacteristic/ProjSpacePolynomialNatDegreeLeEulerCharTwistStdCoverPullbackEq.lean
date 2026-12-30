/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Topology.KrullDimension
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.OModulePresheafEulerChar
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Nyll.SchemeTheory.Modules.PresheafInternalHom
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PresheafPullbackMonoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.SheafEulerPolynomialTensorTensorPowEq
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.ProjPresentationLinearMapSectionsTensorPowTwistObj
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.EquivModulesIso
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.CoherentModules
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.QuasicoherentModules
public import Nyll.SchemeTheory.HomologicalAlgebra.FiniteDimensionalExactSequences
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceProjPresentationToProjEqLocallyTrivial
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceTopologicalKrullDimLe

/-! # Hilbert polynomials from tensor powers -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry

open Scheme.Modules (toOModulePresheaf)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace OModulePresheaf

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

theorem tensorPowerPolynomial [IsProper f] (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (K : X.OrderedAffineCover) {d : ℕ} (hd : topologicalKrullDim X ≤ d) :
    ∃ p : Polynomial ℚ, p.natDegree ≤ d ∧
      ∀ n : ℕ, ((toOModulePresheaf f (L.tensorPow n)).eulerChar K : ℚ) = p.eval (n : ℚ) := by
  have unit : Scheme.Modules.IsInvertible (𝟙_ X.Modules) := Scheme.Modules.IsInvertible.unit X
  have cancel (n : ℕ) :
      (toOModulePresheaf f (𝟙_ X.Modules ⊗ L.tensorPow n)).eulerChar K =
        (toOModulePresheaf f (L.tensorPow n)).eulerChar K := by
    have eqs := nonempty_cechEquiv_ofModules_of_iso f (λ_ (L.tensorPow n)) K
    exact eulerChar_eq_of_cech_equiv _ K eqs.1 eqs.2.1
  have poly := exists_polynomial_forall_eulerChar_tensor_tensorPow_eq f K (𝟙_ X.Modules)
    (isCoherent_ofModules_of_locallyTrivial f _ unit.exists_trivialization)
    (isQuasicoherent_ofModules_of_locallyTrivial f _ unit.exists_trivialization)
    ⊤ (supportedIn_univ _) d ((topologicalKrullDim_subspace_le X _).trans hd) L
    hL.exists_trivialization
  simp_rw [cancel] at poly
  exact poly

end OModulePresheaf

namespace Scheme.Modules.ProjPresentation

open OModulePresheaf

/-- The local comparison is bijective on every intersection in the standard cover.
Use it on all degrees at once, with the standard Čech comparison on cocycles and quotients. -/
theorem twistCechEquiv {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    [IsSeparated f] {L : X.Modules} {N : ℕ} (P : L.ProjPresentation f N)
    (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)) [IsAffineHom φ]
    (eq : P.toProj = φ) (n : ℕ) :
    let K := ProjSpace.stdCoverPullback φ
    let F := toOModulePresheaf f (L.tensorPow n)
    let G := ProjSpace.twist f φ n
    Nonempty (F.H0 K ≃ₗ[k] G.H0 K) ∧ ∀ q, Nonempty (F.HSucc K q ≃ₗ[k] G.HSucc K q) := by
  subst φ
  intro K F G
  obtain ⟨e, _, natural, bij⟩ := P.exists_linearMap_sections_tensorPow_twistObj n
  let map : OModulePresheaf.Hom F G :=
    { app := fun U =>
        let := Scheme.TwoAffineOpenCover.algebraOfHom f U
        let z : F.obj U →ₗ[Γ(X, U)] G.obj U := e U
        z.restrictScalars k
      app_smul := fun U => (e U).map_smul
      naturality := fun h => LinearMap.ext (natural _ _ h) }
  have iso (q : ℕ) : Function.Bijective (map.toAffHom.cochainMap K q) := by
    refine Function.Bijective.piMap (f := fun s : K.Idx q => fun x => map.app (K.inter s) x) ?_
    intro s
    exact bij _ (s.val 0).down (K.inter_le s 0)
  let E (q : ℕ) := LinearEquiv.ofBijective _ (iso q)
  have comm (q : ℕ) (x : F.cochain K q) :
      E (q + 1) (F.d K q x) = G.d K q (E q x) :=
    LinearMap.congr_fun (map.toAffHom.cochainMap_comp_d K q) x
  exact ⟨⟨LinearEquiv.cochainKernelEquiv (F.d K) (G.d K) E comm 0⟩,
    fun q => ⟨LinearEquiv.cochainQuotientEquiv (F.d K) (G.d K) E comm q⟩⟩

end Scheme.Modules.ProjPresentation

namespace ProjSpace

theorem exists_polynomial_natDegree_le_forall_eulerChar_twist_stdCoverPullback_eq
    {k : Type u} [Field k] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ι] :
    ∃ P : Polynomial ℚ, P.natDegree ≤ n ∧
      ∀ d : ℕ,
        ((ProjSpace.twist (ι ≫ ProjSpace.π k n) ι d).eulerChar (ProjSpace.stdCoverPullback ι) : ℚ)
          = P.eval (d : ℚ) := by
  obtain ⟨L, P, eq, localUnit⟩ := exists_projPresentation_toProj_eq_and_locallyTrivial ι
  let f := ι ≫ π k n
  let K := stdCoverPullback ι
  obtain ⟨Q, bound, eval⟩ := OModulePresheaf.tensorPowerPolynomial f L ⟨localUnit⟩ K
    (topologicalKrullDim_le_of_isClosedImmersion ι)
  refine ⟨Q, bound, fun d => ?_⟩
  have e := P.twistCechEquiv ι eq d
  have h := (toOModulePresheaf f (L.tensorPow d)).eulerChar_eq_of_cech_equiv K e.1 e.2
  exact (congrArg (Int.cast : ℤ → ℚ) h.symm).trans (eval d)

end ProjSpace

end AlgebraicGeometry
