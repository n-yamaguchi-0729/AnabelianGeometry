/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.ProfiniteIntegers.GeometricQuotient
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ResidueAlgebraicClosureDegree

/-! # Recovering unmarked arithmetic quotients over finite fields -/

public section

universe u

open Function ClassFormation LocalClassFieldTheory ProCGroups.Abelian

namespace AnabelianGeometry.ArithmeticIsomorphisms

variable {k l κ L : Type*}
    [Field k] [Finite k] [Field l] [Finite l] [Field κ] [Field L]
    [Algebra k κ] [Algebra l L] [IsAlgClosure k κ] [IsAlgClosure l L]
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (p : G →* Gal(κ/k)) (q : G →* Gal(L/l))
    (hp : Surjective p) (hq : Surjective q) (hcp : Continuous p) (hcq : Continuous q)

include hp hq hcp hcq

/-- A containment of geometric kernels of two arithmetic projections
over finite fields automatically gives equality. -/
theorem finite_base_ker_eq_of_le (h : p.ker ≤ q.ker) : p.ker = q.ker := by
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed l
  let := Fintype.ofFinite k
  let := Fintype.ofFinite l
  exact ker_eq_of_zHat_ker_le (residueAbsoluteFrobeniusEquivIn k κ)
    (residueAbsoluteFrobeniusEquivIn l L) p q hp hq hcp hcq h

/-- A compact arithmetic group over a finite field with torsion
geometric image in its abelianization has an intrinsic geometric
kernel among all finite-field arithmetic projections. -/
theorem existsUnique_finite_baseEquiv_of_torsion [IsTopologicalGroup G]
    (h : ∀ x, p x = 1 → IsOfFinOrder (TopologicalAbelianization.mk G x)) :
    ∃! e : Gal(κ/k) ≃ₜ* Gal(L/l), ∀ x, e (p x) = q x := by
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed l
  let := Fintype.ofFinite k
  let := Fintype.ofFinite l
  exact existsUnique_zHat_equiv_of_torsion (residueAbsoluteFrobeniusEquivIn k κ)
    (residueAbsoluteFrobeniusEquivIn l L) p q hp hq hcp hcq h

end AnabelianGeometry.ArithmeticIsomorphisms
