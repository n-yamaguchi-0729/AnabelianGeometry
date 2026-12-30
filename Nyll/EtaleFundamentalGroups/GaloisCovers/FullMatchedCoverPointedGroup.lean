/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.NormalCoverInclusionAfterPath
public import Nyll.EtaleFundamentalGroups.GeometricFiber.NormalCoverConstantRange
public import Nyll.GaloisCohomology.Topology.FiniteExtensionGalois

/-! # Original marked group comparisons for matched normal covers -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups ProCGroups.Abelian

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- The inclusion maps of two matched normal covers intertwine the full
equivalence of their ambient groups, using the specified paths to the
original points on both curves. -/
theorem exists_fullGroupEquiv_of_matchedNormalCoverPaths
    {S T : Scheme.{u}} [ConnectedSpace S] [ConnectedSpace T]
    (A : FiniteEtale S) (B : FiniteEtale T) [IsGalois A] [IsGalois B]
    {Ω Λ ΩA ΛB : Type u} [Field Ω] [Field Λ] [Field ΩA] [Field ΛB]
    [IsSepClosed Ω] [IsSepClosed Λ] [IsSepClosed ΩA] [IsSepClosed ΛB]
    (x : Spec (.of Ω) ⟶ S) (y : Spec (.of Λ) ⟶ T)
    (a : Spec (.of ΩA) ⟶ A.left) (b : Spec (.of ΛB) ⟶ B.left)
    (s : fiber (a ≫ A.hom) ≅ fiber x) (t : fiber (b ≫ B.hom) ≅ fiber y)
    (w : (fiber x).obj A) (v : (fiber y).obj B)
    (e : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y))
    (h : MulAction.stabilizer π₁ᵉᵗ(y) v =
      (MulAction.stabilizer π₁ᵉᵗ(x) w).comap e.symm.toMonoidHom) :
    ∃ r : π₁ᵉᵗ(a) ≃ₜ* π₁ᵉᵗ(b),
      ∀ z, (continuousConjAut t) (fundamentalGroupHom B.hom b (r z)) =
        e ((continuousConjAut s) (fundamentalGroupHom A.hom a z)) := by
  let N := MulAction.stabilizer π₁ᵉᵗ(x) w
  let M := MulAction.stabilizer π₁ᵉᵗ(y) v
  let : N.Normal := stabilizer_normal_of_isGalois (fiber x) A w
  let : M.Normal := stabilizer_normal_of_isGalois (fiber y) B v
  obtain ⟨i, hi⟩ := exists_normalCoverGroupEquiv_of_fiberIso x A w N rfl a s
  obtain ⟨j, hj⟩ := exists_normalCoverGroupEquiv_of_fiberIso y B v M rfl b t
  have hM : M = N.comap e.symm.toMonoidHom := h
  let d := subgroupEquivOfMem e N M (fun z => by
    rw [hM]
    change z ∈ N ↔ e.symm (e z) ∈ N
    rw [e.symm_apply_apply])
  refine ⟨i.trans (d.trans j.symm), fun z => ?_⟩
  exact (hj _).symm.trans ((congrArg Subtype.val (j.apply_symm_apply (d (i z)))).trans
    (congrArg e (hi z)))

/-- The unshifted image of a Galois cover group is normal. -/
private theorem normal_range_fundamentalGroupHom_of_isGalois
    {S : Scheme.{u}} [ConnectedSpace S] (A : FiniteEtale S) [IsGalois A]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ A.left) :
    (fundamentalGroupHom A.hom a).toMonoidHom.range.Normal := by
  let N := MulAction.stabilizer π₁ᵉᵗ(a ≫ A.hom) (liftedFiberPoint A a)
  let r := fundamentalGroupEquivStabilizerOfLift A a
  have hN : (fundamentalGroupHom A.hom a).toMonoidHom.range = N := by
    ext z
    constructor
    · rintro ⟨b, rfl⟩
      exact (fundamentalGroupEquivStabilizerOfLift_coe A a b) ▸ (r b).property
    · intro hz
      exact ⟨r.symm ⟨z, hz⟩, (fundamentalGroupEquivStabilizerOfLift_coe A a _).symm.trans
        (congrArg Subtype.val (r.apply_symm_apply ⟨z, hz⟩))⟩
  rw [hN]
  exact stabilizer_normal_of_isGalois (fiber (X := S) (a ≫ A.hom)) A (liftedFiberPoint A a)

/-- The two normal covers, matched by the original full marked arithmetic
equivalence, have the same embedded full constants in the common closure. -/
theorem exists_unique_fullConstantAlgEquiv_of_native_normalCoverSquare
    (k E₁ E₂ K : Type) [Field k] [Field E₁] [Field E₂] [Field K]
    [Algebra k E₁] [Algebra k E₂] [Algebra E₁ K] [Algebra E₂ K] [Algebra k K]
    [IsScalarTower k E₁ K] [IsScalarTower k E₂ K] [_root_.IsGalois k K]
    [IsSepClosure k K] [IsSepClosure E₁ K] [IsSepClosure E₂ K]
    {S T : Scheme} [ConnectedSpace S] [ConnectedSpace T]
    (f : S ⟶ Spec (.of k)) (g : T ⟶ Spec (.of k))
    [GeometricallyConnected f] [GeometricallyConnected g]
    (A : FiniteEtale S) (B : FiniteEtale T) [IsGalois A] [IsGalois B]
    (c : A.left ⟶ Spec (.of E₁)) (d : B.left ⟶ Spec (.of E₂))
    [GeometricallyConnected c] [GeometricallyConnected d]
    (hA : A.hom ≫ f = c ≫ Spec.algebraMap k E₁)
    (hB : B.hom ≫ g = d ≫ Spec.algebraMap k E₂)
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (a : Spec (.of Ω) ⟶ A.left) (b : Spec (.of Λ) ⟶ B.left)
    (r : π₁ᵉᵗ(a) ≃ₜ* π₁ᵉᵗ(b))
    (hr : ∀ z, arithmeticFundamentalGroupHom k K g (b ≫ B.hom)
        (fundamentalGroupHom B.hom b (r z)) =
      arithmeticFundamentalGroupHom k K f (a ≫ A.hom) (fundamentalGroupHom A.hom a z)) :
    ∃! θ : E₁ ≃ₐ[k] E₂, ∀ z, algebraMap E₂ K (θ z) = algebraMap E₁ K z := by
  have h₁ := arithmeticCoverProjection_range_of_normal k E₁ K f c A.hom hA a
    (normal_range_fundamentalGroupHom_of_isGalois A a)
  have h₂ := arithmeticCoverProjection_range_of_normal k E₂ K g d B.hom hB b
    (normal_range_fundamentalGroupHom_of_isGalois B b)
  apply GaloisCohomology.exists_unique_algEquiv_of_galoisRestrictScalars_range_eq k E₁ K E₂
  rw [← h₁, ← h₂]
  ext σ
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨r z, hr z⟩
  · rintro ⟨z, rfl⟩
    exact ⟨r.symm z, (hr (r.symm z)).symm.trans
      (congrArg (fun v => arithmeticFundamentalGroupHom k K g (b ≫ B.hom)
        (fundamentalGroupHom B.hom b v)) (r.apply_symm_apply z))⟩

end AlgebraicGeometry.FiniteEtale
