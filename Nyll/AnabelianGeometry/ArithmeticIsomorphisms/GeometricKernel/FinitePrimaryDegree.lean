/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.ProfiniteIntegers.PrimaryDegree
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.FiniteQuotients

/-! # Prime coordinates of geometric kernels over finite fields -/

@[expose] public section

universe u

open Function ClassFormation LocalClassFieldTheory

namespace AnabelianGeometry.ArithmeticIsomorphisms

variable (k κ : Type*) [Field k] [Finite k] [Field κ] [Algebra k κ]
    [IsAlgClosure k κ] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The ℓ-adic coordinate of finite-field Galois degree. -/
noncomputable def finiteFieldPrimaryDegree : Gal(κ/k) →ₜ* Multiplicative (PadicInt ℓ) :=
  let := Fintype.ofFinite k
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  (zHatPrimaryDegree ℓ).comp (residueAbsoluteDegreeIn k κ)

/-- Prime coordinates jointly detect the identity on a finite-field
absolute Galois group. -/
theorem finiteField_eq_one_of_primaryDegree (x : Gal(κ/k))
    (h : ∀ r : ℕ, ∀ [Fact r.Prime], finiteFieldPrimaryDegree k κ r x = 1) :
    x = 1 := by
  let := Fintype.ofFinite k
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  apply (residueAbsoluteFrobeniusEquivIn k κ).symm.injective
  rw [map_one]
  exact zHat_eq_one_of_primaryDegree _ h

variable {k κ} {l L : Type*} [Field l] [Finite l] [Field L]
    [Algebra l L] [IsAlgClosure l L]
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (p : G →* Gal(κ/k)) (q : G →* Gal(L/l)) (hp : Surjective p) (hq : Surjective q)
    (hcp : Continuous p) (hcq : Continuous q)

include hp hq hcp hcq

/-- To identify both ℓ-adic kernels, it suffices to know that the
second ℓ-adic degree kills the entire first geometric kernel. -/
theorem finite_primaryDegree_iff_of_ker_le
    (h : ∀ g, p g = 1 → finiteFieldPrimaryDegree l L ℓ (q g) = 1) (x : G) :
    finiteFieldPrimaryDegree k κ ℓ (p x) = 1 ↔ finiteFieldPrimaryDegree l L ℓ (q x) = 1 := by
  let := Fintype.ofFinite k
  let := Fintype.ofFinite l
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed l
  let a := (residueAbsoluteFrobeniusEquivIn k κ).symm
  let b := (residueAbsoluteFrobeniusEquivIn l L).symm
  exact zHat_primaryDegree_iff_of_ker_le ℓ (a.toMulEquiv.toMonoidHom.comp p)
    (b.toMulEquiv.toMonoidHom.comp q) (a.surjective.comp hp) (b.surjective.comp hq)
    (a.continuous_toFun.comp hcp) (b.continuous_toFun.comp hcq)
    (fun g hg ↦ h g ((map_eq_one_iff a a.injective).mp hg)) x

/-- The entire arithmetic quotient follows if for each prime one
of the two projection tests kills the opposite geometric kernel.
The testing direction may vary with the prime. -/
theorem existsUnique_finite_baseEquiv_of_primary
    (h : ∀ r : ℕ, ∀ [Fact r.Prime],
      (∀ g, p g = 1 → finiteFieldPrimaryDegree l L r (q g) = 1) ∨
      (∀ g, q g = 1 → finiteFieldPrimaryDegree k κ r (p g) = 1)) :
    ∃! e : Gal(κ/k) ≃ₜ* Gal(L/l), ∀ x, e (p x) = q x := by
  apply ProCGroups.existsUnique_continuousMulEquiv_of_ker_eq p q hp hq hcp hcq
  apply finite_base_ker_eq_of_le p q hp hq hcp hcq
  intro g hg
  apply finiteField_eq_one_of_primaryDegree
  intro r hr
  rcases h r with a | b
  · exact a g hg
  apply (finite_primaryDegree_iff_of_ker_le r q p hq hp hcq hcp b g).mpr
  rw [MonoidHom.mem_ker.mp hg, map_one]

end AnabelianGeometry.ArithmeticIsomorphisms
