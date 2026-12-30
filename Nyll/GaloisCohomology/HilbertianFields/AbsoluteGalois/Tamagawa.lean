/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.AlgebraicClosure
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.KernelExactness

/-!
# Tamagawa's kernel criterion over Hilbertian fields

The intrinsic description of a geometric kernel recovers arithmetic
quotients from total groups. In particular an isomorphism of total
groups automatically identifies the kernels.
-/

@[expose] public section

namespace HilbertianFields

open ProCGroups.FiniteGeneration ProCGroups.FiniteStepSolvableQuotients

universe u v

variable {K : Type u} [Field K] {L : Type v} [Field L]
  {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The Tamagawa kernel criterion for a surjection to the Galois group
of any choice of separable closure. -/
theorem IsHilbertian.isGreatest_ker_of_sepClosure (hK : IsHilbertian K)
    {Ω : Type v} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (π : G →ₜ* Gal(Ω/K))
    (hπ : Function.Surjective π) (hg : TopologicallyFinitelyGenerated π.toMonoidHom.ker) :
    IsGreatest (finitelyGeneratedClosedNormals G) π.toMonoidHom.ker :=
  isGreatest_ker_of_finitelyGenerated π hπ.denseRange
    (fun N hN ↦ by
      have : N.Normal := hN.1
      exact hK.normal_eq_bot_of_finitelyGenerated hN.2.2) hg

variable (π : G →ₜ* Field.absoluteGaloisGroup K)
  (hπ : Function.Surjective π)

include hπ

omit [IsTopologicalGroup G] in
/-- Every normal subgroup contained in a small subgroup dies under
any continuous surjection to an absolute Galois group over a Hilbertian
field. No smallness hypothesis is required on the kernel. -/
theorem IsHilbertian.normal_le_ker_of_le_small (hK : IsHilbertian K)
    {N U : Subgroup G} [N.Normal] (hle : N ≤ U) (hs : HasFiniteOpenSubgroupsOfIndex U) :
    N ≤ π.toMonoidHom.ker := by
  have : (N.map π.toMonoidHom).Normal := ‹N.Normal›.map _ hπ
  exact (N.map_eq_bot_iff (f := π.toMonoidHom)).mp
    (hK.absolute_normal_eq_bot_of_le_small (Subgroup.map_mono hle) (small_map π hs))

omit [IsTopologicalGroup G] in
/-- When the geometric kernel is small, it is the largest small closed
normal subgroup of the total group. -/
theorem IsHilbertian.isGreatest_small_ker (hK : IsHilbertian K)
    (hs : HasFiniteOpenSubgroupsOfIndex π.toMonoidHom.ker) :
    IsGreatest {N : Subgroup G | N.Normal ∧ IsClosed (N : Set G) ∧
      HasFiniteOpenSubgroupsOfIndex N} π.toMonoidHom.ker := by
  have : T2Space (Field.absoluteGaloisGroup K) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure K/K))
  exact isGreatest_ker_of_small π hπ.denseRange (fun _ _ _ h ↦
    hK.absolute_normal_eq_bot_of_le_small le_rfl h) hs

/-- Any continuous surjection onto the absolute Galois group of a
Hilbertian field kills all topologically finitely generated normal subgroups. -/
theorem IsHilbertian.normal_le_ker (hK : IsHilbertian K)
    {N : Subgroup G} [N.Normal] (hN : TopologicallyFinitelyGenerated N) :
    N ≤ π.toMonoidHom.ker := by
  have : (N.map π.toMonoidHom).Normal := ‹N.Normal›.map _ hπ
  exact (N.map_eq_bot_iff (f := π.toMonoidHom)).mp
    (hK.absolute_normal_eq_bot_of_finitelyGenerated
      (topologicallyFinitelyGenerated_of_continuousSurjective _
        (subgroupImage_surjective π N) hN))

omit hπ in
/-- The recognition criterion applies even to continuous maps with dense
image into the absolute Galois group. No compactness of the source is required. -/
theorem IsHilbertian.isGreatest_ker_of_denseRange (hK : IsHilbertian K)
    (f : G →ₜ* Field.absoluteGaloisGroup K) (hf : DenseRange f)
    (h : TopologicallyFinitelyGenerated f.toMonoidHom.ker) :
    IsGreatest (finitelyGeneratedClosedNormals G) f.toMonoidHom.ker := by
  have : T2Space (Field.absoluteGaloisGroup K) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure K/K))
  exact isGreatest_ker_of_finitelyGenerated f hf (fun N hN ↦ by
    have : N.Normal := hN.1
    exact hK.absolute_normal_eq_bot_of_finitelyGenerated hN.2.2) h

variable (hg : TopologicallyFinitelyGenerated π.toMonoidHom.ker)

include hg

/-- The Tamagawa kernel criterion. A topologically finitely generated
kernel of an arithmetic projection over a Hilbertian field is the largest
topologically finitely generated closed normal subgroup of the total group. -/
theorem IsHilbertian.isGreatest_ker (hK : IsHilbertian K) :
    IsGreatest (finitelyGeneratedClosedNormals G) π.toMonoidHom.ker :=
  hK.isGreatest_ker_of_denseRange π hπ.denseRange hg

/-- The arithmetic kernel is invariant under all continuous automorphisms
of the total group, with no compatibility condition on the automorphisms. -/
theorem IsHilbertian.topologicallyCharacteristic_ker (hK : IsHilbertian K) :
    π.toMonoidHom.ker.TopologicallyCharacteristic :=
  topologicallyCharacteristic_of_isGreatest (hK.isGreatest_ker π hπ hg)

omit hg in
/-- Every centralizer of an open subgroup of the total group lies
in the geometric kernel. -/
theorem IsHilbertian.isSlimModulo_ker [CompactSpace G] (hK : IsHilbertian K) :
    IsSlimModulo G π.toMonoidHom.ker :=
  isSlimModulo_of_finitelyGeneratedClosedNormals_le
    (fun N h ↦ by
      have : N.Normal := h.1
      exact hK.normal_le_ker π hπ h.2.2)

variable (ρ : H →ₜ* Field.absoluteGaloisGroup L)
  (hρ : Function.Surjective ρ) (hh : TopologicallyFinitelyGenerated ρ.toMonoidHom.ker)

include hρ hh

/-- Isomorphisms of total groups identify the two geometric kernels, even
when the projections and base fields are different. -/
theorem IsHilbertian.map_ker_eq (hK : IsHilbertian K) (hL : IsHilbertian L)
    (e : G ≃ₜ* H) : π.toMonoidHom.ker.map e.toMulEquiv.toMonoidHom = ρ.toMonoidHom.ker :=
  map_eq_of_isGreatest e (hK.isGreatest_ker π hπ hg) (hL.isGreatest_ker ρ hρ hh)

/-- The induced isomorphism of absolute Galois groups is uniquely
determined by the isomorphism of total groups. -/
theorem IsHilbertian.existsUnique_absolute_equiv [CompactSpace G]
    (hK : IsHilbertian K) (hL : IsHilbertian L)
    (e : G ≃ₜ* H) :
    ∃! φ : Field.absoluteGaloisGroup K ≃ₜ* Field.absoluteGaloisGroup L,
      ∀ x, φ (π x) = ρ (e x) := by
  have : T2Space (Field.absoluteGaloisGroup K) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure K/K))
  have : T2Space (Field.absoluteGaloisGroup L) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure L/L))
  exact existsUnique_equiv_of_isGreatest π ρ hπ hρ
    (hK.isGreatest_ker π hπ hg) (hL.isGreatest_ker ρ hρ hh) e

end HilbertianFields
