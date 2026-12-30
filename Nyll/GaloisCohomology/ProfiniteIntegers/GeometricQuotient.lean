/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.ProfiniteIntegers.Hopfian
public import Nyll.ProCGroups.Topologies.CommonQuotient
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization

/-! # Intrinsic quotients by geometric subgroups with torsion image -/

public section

universe u

open Function ProCGroups.Abelian

namespace ClassFormation

variable {G : Type u} {Γ Δ : Type*} [Group G] [Group Γ] [Group Δ]
    [TopologicalSpace G] [TopologicalSpace Γ] [TopologicalSpace Δ] [IsTopologicalGroup G]

/-- An element of finite order after topological abelianization
belongs to the kernel of each continuous profinite degree map. -/
theorem eq_one_of_isOfFinOrder_abelianization
    (j : Multiplicative ZHat ≃ₜ* Δ) (q : G →* Δ) (hcq : Continuous q)
    (x : G) (hx : IsOfFinOrder (TopologicalAbelianization.mk G x)) : q x = 1 := by
  let f : G →ₜ* Multiplicative ZHat :=
    ⟨j.symm.toMulEquiv.toMonoidHom.comp q, j.symm.continuous_toFun.comp hcq⟩
  apply j.symm.injective
  rw [map_one]
  exact ((TopologicalAbelianization.lift f).toMonoidHom.isOfFinOrder hx).eq_one'

/-- The profinite degree quotient is intrinsic when the image
of its kernel in the abelianization is torsion. Only the first
quotient needs this condition. -/
theorem existsUnique_zHat_equiv_of_torsion
    [CompactSpace G] [T2Space Γ] [T2Space Δ]
    (i : Multiplicative ZHat ≃ₜ* Γ) (j : Multiplicative ZHat ≃ₜ* Δ)
    (p : G →* Γ) (q : G →* Δ) (hp : Surjective p) (hq : Surjective q)
    (hcp : Continuous p) (hcq : Continuous q)
    (h : ∀ x, p x = 1 → IsOfFinOrder (TopologicalAbelianization.mk G x)) :
    ∃! e : Γ ≃ₜ* Δ, ∀ x, e (p x) = q x := by
  apply ProCGroups.existsUnique_continuousMulEquiv_of_ker_eq p q hp hq hcp hcq
  apply ker_eq_of_zHat_ker_le i j p q hp hq hcp hcq
  exact fun x hx ↦ eq_one_of_isOfFinOrder_abelianization j q hcq x (h x hx)

omit [TopologicalSpace Γ] in
/-- A finite kernel after abelianization suffices for the intrinsic
profinite degree quotient, even after passage to an intermediate quotient. -/
theorem isOfFinOrder_of_finite_abelian_ker
    (a : TopologicalAbelianization G →* Γ) (ha : Finite a.ker)
    (x : G) (hx : a (TopologicalAbelianization.mk G x) = 1) :
    IsOfFinOrder (TopologicalAbelianization.mk G x) :=
  a.ker.subtype.isOfFinOrder (isOfFinOrder_of_finite
    (⟨TopologicalAbelianization.mk G x, hx⟩ : a.ker))

end ClassFormation
