/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.GeometricTameTorsion
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.FinitePrimaryDegree
public import Nyll.EtaleFundamentalGroups.Tame.PadicCharacters
public import Nyll.ProCGroups.Abelian.QuotientTorsion
public import Nyll.EtaleFundamentalGroups.Tame.EmptyBoundaryTameComparison

/-! # Recovering arithmetic degrees by tame reciprocity -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame ProCGroups.Abelian
open AnabelianGeometry.ArithmeticIsomorphisms LocalClassFieldTheory

namespace AnabelianGeometry.FiniteField

attribute [local instance] GeometricallyIrreducible.geometricallyConnected

variable {k : Type u} [Field k] [Finite k]
    (κ : Type u) [Field κ] [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
    {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
    (j : U ⟶ X) [IsOpenImmersion j] [GeometricallyIntegral (j ≫ c)]
    {K : Type u} [Field K] [IsSepClosed K] (x : Spec (.of K) ⟶ U)

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) x

/-- Every integral ℓ-adic character of the original arithmetic group
vanishes on the geometric kernel for ℓ invertible in the base field. -/
theorem padicCharacter_eq_one_geometric (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    [CharP k p] (h : p ≠ ℓ) (χ : π₁ᵉᵗ(x) →ₜ* Multiplicative (PadicInt ℓ))
    (g : π₁ᵉᵗ(x)) (hg : π g = 1) : χ g = 1 :=
  character_eq_one_of_quotient_torsion (tameProjection c j x)
    (tameProjection_surjective c j x) χ
    (tameProjection_ker_le_padicCharacter c j p ℓ h x χ) g
    (tame_abelian_isOfFinOrder κ c j x g hg)

variable {l L : Type*} [Field l] [Finite l] [Field L] [Algebra l L] [IsAlgClosure l L]

/-- Every unmarked continuous epimorphism to a finite field Galois
group has the original ℓ-adic kernel, for every ℓ distinct from the
source characteristic. -/
theorem finite_primaryDegree_iff (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    [CharP k p] (h : p ≠ ℓ) (q : π₁ᵉᵗ(x) →* Gal(L/l)) (hq : Function.Surjective q)
    (hcq : Continuous q) (g : π₁ᵉᵗ(x)) :
    finiteFieldPrimaryDegree k κ ℓ (π g) = 1 ↔ finiteFieldPrimaryDegree l L ℓ (q g) = 1 := by
  let χ := (finiteFieldPrimaryDegree l L ℓ).comp (⟨q, hcq⟩ : π₁ᵉᵗ(x) →ₜ* Gal(L/l))
  exact finite_primaryDegree_iff_of_ker_le ℓ (π).toMonoidHom q
    (arithmeticFundamentalGroupHom_surjective k κ (j ≫ c) x)
    hq (π).continuous hcq (padicCharacter_eq_one_geometric κ c j x p ℓ h χ) g

/-- A continuous epimorphism to any finite-field absolute Galois
group killing wild inertia already recovers the entire arithmetic
quotient. No marking, common cardinality or common characteristic
is required. -/
theorem existsUnique_baseEquiv_of_tame
    (q : π₁ᵉᵗ(x) →* Gal(L/l)) (hq : Function.Surjective q) (hcq : Continuous q)
    (h : (tameProjection c j x).toMonoidHom.ker ≤ q.ker) :
    ∃! e : Gal(κ/k) ≃ₜ* Gal(L/l), ∀ g, e (π g) = q g := by
  let := Fintype.ofFinite l
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed l
  let d := (residueAbsoluteFrobeniusEquivIn l L).symm
  let χ := (ContinuousMonoidHom.ofClass d).comp (⟨q, hcq⟩ : π₁ᵉᵗ(x) →ₜ* Gal(L/l))
  have hp := arithmeticFundamentalGroupHom_surjective k κ (j ≫ c) x
  apply ProCGroups.existsUnique_continuousMulEquiv_of_ker_eq (π).toMonoidHom q
    hp hq (π).continuous hcq
  apply finite_base_ker_eq_of_le (π).toMonoidHom q hp hq (π).continuous hcq
  intro g hg
  apply (map_eq_one_iff d d.injective).mp
  refine character_eq_one_of_quotient_torsion (tameProjection c j x)
    (tameProjection_surjective c j x) χ ?_ g (tame_abelian_isOfFinOrder κ c j x g hg)
  exact fun u hu ↦ (map_eq_one_iff d d.injective).mpr (h hu)

/-- For empty boundary the geometric subgroup of the full étale
group is intrinsic among all continuous finite-field projections. -/
theorem existsUnique_baseEquiv_of_empty_boundary (hj : Function.Surjective j)
    (q : π₁ᵉᵗ(x) →* Gal(L/l)) (hq : Function.Surjective q) (hcq : Continuous q) :
    ∃! e : Gal(κ/k) ≃ₜ* Gal(L/l), ∀ g, e (π g) = q g := by
  apply existsUnique_baseEquiv_of_tame κ c j x q hq hcq
  intro g hg
  have he := (map_eq_one_iff (tameProjection c j x)
    (tameProjection_bijective_of_surjective_open c j hj x).1).mp hg
  exact he ▸ q.ker.one_mem

/-- Every unmarked continuous epimorphism out of the actual tame
group recovers the original degree, on every representative. -/
theorem existsUnique_baseEquiv_tameProjection
    (q : π₁ᵗ(c, j, x) →* Gal(L/l)) (hq : Function.Surjective q) (hcq : Continuous q) :
    ∃! e : Gal(κ/k) ≃ₜ* Gal(L/l), ∀ g, e (π g) = q (tameProjection c j x g) := by
  apply existsUnique_baseEquiv_of_tame κ c j x (q.comp (tameProjection c j x).toMonoidHom)
    (hq.comp (tameProjection_surjective c j x)) (hcq.comp (tameProjection c j x).continuous)
  intro g hg
  exact (congrArg q (MonoidHom.mem_ker.mp hg)).trans (map_one q)

/-- For an unmarked smooth proper curve, with no compactification
data, the full étale group determines the arithmetic kernel. -/
theorem existsUnique_baseEquiv_proper [GeometricallyIntegral c]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ X)
    (q : π₁ᵉᵗ(y) →* Gal(L/l)) (hq : Function.Surjective q) (hcq : Continuous q) :
    ∃! e : Gal(κ/k) ≃ₜ* Gal(L/l), ∀ g, e (arithmeticFundamentalGroupHom k κ c y g) = q g := by
  have : GeometricallyIntegral (𝟙 X ≫ c) := by rw [Category.id_comp]; infer_instance
  have h := existsUnique_baseEquiv_of_empty_boundary κ c (𝟙 X) y
    (fun z ↦ ⟨z, rfl⟩) q hq hcq
  rwa [Category.id_comp] at h

end AnabelianGeometry.FiniteField
