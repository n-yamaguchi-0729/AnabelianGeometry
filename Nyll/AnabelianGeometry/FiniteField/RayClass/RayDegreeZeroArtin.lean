/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.DecompositionSectionGeneration
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.ClassGroup.NormalizedDegreeSurjective

/-! # Degree-zero absolute ray reciprocity -/

@[expose] public section

open AlgebraicCurve ClassFormation LocalClassFieldTheory

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
  [HasPrincipalDivisors k K]

local notation "G" => localAbsoluteAbelianProfinite K

/-- On a ray class, the profinite arithmetic degree is its original normalized
integer degree embedded in the profinite integers. -/
theorem rayAbelianDegree_rayClassAbsoluteArtin_mk (m : Modulus k K)
    (c : IdeleClassGroup k K) :
    rayAbelianDegree m (rayClassAbsoluteArtin m (QuotientGroup.mk' (rayClassSubgroup m) c)) =
      Multiplicative.ofAdd
        (((IdeleClassGroup.normalizedDegree (k := k) (K := K) c).toAdd : ℤ) : ZHat) := by
  rw [rayClassAbsoluteArtin_mk, rayAbelianDegree_mk, absoluteAbelianDegree_artin]

/-- Reciprocity recognizes degree zero exactly, even when the chosen
constant field is smaller than the full constant field. -/
theorem rayAbelianDegree_rayClassAbsoluteArtin_eq_one_iff (m : Modulus k K)
    (a : RayClassGroup m) :
    rayAbelianDegree m (rayClassAbsoluteArtin m a) = 1 ↔ degree m a = 1 := by
  obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective (rayClassSubgroup m) a
  rw [rayAbelianDegree_rayClassAbsoluteArtin_mk, degree_mk,
    ← IdeleClassGroup.normalizedDegree_eq_one_iff]
  constructor
  · intro h
    apply Multiplicative.ext
    exact zHat_intCast_injective (by
      simpa only [toAdd_ofAdd, toAdd_one, Int.cast_zero] using
        congrArg Multiplicative.toAdd h)
  · intro h
    rw [h, toAdd_one, Int.cast_zero, ofAdd_zero]

/-- The original ray classes have dense Artin image in the profinite quotient. -/
theorem denseRange_rayClassAbsoluteArtin (m : Modulus k K) :
    DenseRange (rayClassAbsoluteArtin m) := by
  have hd : DenseRange (fun c : IdeleClassGroup k K =>
      QuotientGroup.mk' (artinRaySubgroup m) (absoluteArtin k K c)) :=
    (QuotientGroup.mk'_surjective (artinRaySubgroup m)).denseRange.comp
      (absoluteArtin_denseRange k K) QuotientGroup.continuous_mk
  apply hd.mono
  rintro a ⟨c, rfl⟩
  exact ⟨QuotientGroup.mk' (rayClassSubgroup m) c, rayClassAbsoluteArtin_mk m c⟩

/-- The degree-zero ray-class subgroup maps onto the kernel of arithmetic
degree in the actual profinite ray quotient. -/
theorem map_degreeZero_rayClassAbsoluteArtin (m : Modulus k K) :
    (degree m).ker.map (rayClassAbsoluteArtin m) = (rayAbelianDegree m).ker := by
  let R := G ⧸ artinRaySubgroup m
  have hclosed := isClosed_artinRaySubgroup m
  let : IsClosed (artinRaySubgroup m : Set G) := hclosed
  let : TotallyDisconnectedSpace R :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal _ hclosed
  let δ : R →ₜ* ZHatMul := ⟨rayAbelianDegree m, continuous_rayAbelianDegree m⟩
  let q := QuotientGroup.mk' (rayClassSubgroup m)
  let A := rayClassAbsoluteArtin m
  let H := (degree m).ker.map A
  obtain ⟨c, hc⟩ := IdeleClassGroup.exists_normalizedDegree_one (k := k) (K := K)
  let b := q c
  have hb : δ (A b) = Multiplicative.ofAdd (1 : ZHat) := by
    change rayAbelianDegree m (A (q c)) = _
    rw [rayAbelianDegree_rayClassAbsoluteArtin_mk, hc, toAdd_ofAdd, Int.cast_one]
  obtain ⟨s, hs, hs1⟩ :=
    AnabelianGeometry.FiniteField.exists_profinite_section_through_generator δ (A b) hb
  have hsg (z : ℤ) : s (Multiplicative.ofAdd (z : ZHat)) = A (b ^ z) := by
    rw [map_zpow, ← hs1, ← map_zpow]
    congr 1
    change (z : ZHat) = z • (1 : ZHat)
    exact (zsmul_one z).symm
  have hdefect (a : RayClassGroup m) : A a / s (δ (A a)) ∈ H := by
    obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective (rayClassSubgroup m) a
    let z := (IdeleClassGroup.normalizedDegree (k := k) (K := K) d).toAdd
    have hd : δ (A (q d)) = Multiplicative.ofAdd (z : ZHat) :=
      rayAbelianDegree_rayClassAbsoluteArtin_mk m d
    have hdeg : δ (A (q d / b ^ z)) = 1 := by
      rw [map_div, map_zpow, map_div, map_zpow, hd, hb]
      suffices Multiplicative.ofAdd (z : ZHat) =
          Multiplicative.ofAdd (1 : ZHat) ^ z by rw [← this, div_self']
      change (z : ZHat) = z • (1 : ZHat)
      exact (zsmul_one z).symm
    have hmember : q d / b ^ z ∈ (degree m).ker :=
      (rayAbelianDegree_rayClassAbsoluteArtin_eq_one_iff m _).mp hdeg
    exact ⟨q d / b ^ z, hmember, by rw [map_div, hd, hsg]⟩
  have hfinite : Finite (degree m).ker := finite_degreeZero m
  have hHclosed : IsClosed (H : Set R) := by
    change IsClosed (A '' ((degree m).ker : Set (RayClassGroup m)))
    exact ((Set.toFinite _).image A).isClosed
  have hall : ∀ r : R, r / s (δ r) ∈ H := by
    have hcont : Continuous (fun r : R => r / s (δ r)) := by
      simp only [div_eq_mul_inv]
      exact Continuous.mul (show Continuous (fun r : R => r) from continuous_id)
        (continuous_inv.comp (s.continuous_toFun.comp δ.continuous_toFun))
    have hclosed' : IsClosed ((fun r : R => r / s (δ r)) ⁻¹' (H : Set R)) :=
      hHclosed.preimage hcont
    have hsub : Set.range A ⊆ (fun r : R => r / s (δ r)) ⁻¹' (H : Set R) := by
      rintro r ⟨a, rfl⟩
      exact hdefect a
    exact fun r => (closure_minimal hsub hclosed') ((denseRange_rayClassAbsoluteArtin m) r)
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact (rayAbelianDegree_rayClassAbsoluteArtin_eq_one_iff m a).mpr ha
  · intro r hr
    have h := hall r
    change δ r = 1 at hr
    rwa [hr, map_one, div_one] at h

/-- Absolute reciprocity identifies the finite ray-class degree-zero group
with the kernel of profinite arithmetic degree. -/
noncomputable def rayClassDegreeZeroArtinEquiv (m : Modulus k K) :
    (degree m).ker ≃* (rayAbelianDegree m).ker := by
  let f := (rayClassAbsoluteArtin m).comp (degree m).ker.subtype
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (rayClassAbsoluteArtin_injective m h)
  refine (MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr ?_)
  rw [MonoidHom.range_comp, Subgroup.range_subtype, map_degreeZero_rayClassAbsoluteArtin]

end FunctionField.RayClass
