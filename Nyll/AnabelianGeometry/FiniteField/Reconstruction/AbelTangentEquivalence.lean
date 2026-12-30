/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTangentCoordinates

/-! # All affine algebra lifts give geometric tangent vectors -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover

universe u

variable {K : Type u} [Field K] {C : Scheme.{u}} {c : C ⟶ Spec (.of K)}
  (x : SchemeHomOver (𝟙 (Spec (.of K))) c) {U : C.Opens}
  (hu : IsAffineOpen U) (hx : ⊤ ≤ x.val ⁻¹ᵁ U)

/-- Evaluation of functions on the affine chart at the marked point. -/
abbrev tangentEvaluation : Γ(C, U) →+* K :=
  let := algebraOfHom c U
  (affineMarkedSectionEvaluation c x.val x.property U hx).toRingHom

/-- Every compatible algebra lift uniquely gives a geometric tangent vector. -/
theorem tangentCoordinates_bijective : Function.Bijective (tangentCoordinates x hu hx) := by
  let := algebraOfHom c U
  constructor
  · intro v w he
    apply TangentPoints.ext
    rw [← tangentCoordinates_spec x hu hx v, ← tangentCoordinates_spec x hu hx w, he]
  · intro a
    let y := SquareZero.spectrumMap a.val ≫ hu.fromSpec
    have hbase : y ≫ c = SquareZero.toBase K K := by
      unfold y
      rw [Category.assoc, ← specMap_algebraMap_eq_fromSpec_comp c hu]
      exact SquareZero.spectrumMap_over a.val
    have hred : SquareZero.basePoint K K ≫ y = x.val := by
      have he : CommRingCat.ofHom a.val.toRingHom ≫
          CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom =
          CommRingCat.ofHom (tangentEvaluation x hx) :=
        CommRingCat.hom_ext (RingHom.ext a.property)
      unfold y SquareZero.basePoint SquareZero.spectrumMap
      rw [← Spec.map_comp_assoc, he]
      exact hu.fromSpec_coordinates _ _
    let v : TangentPoints c x.val K := ⟨y, hbase, hred⟩
    refine ⟨v, ?_⟩
    have eq : CommRingCat.ofHom (tangentCoordinates x hu hx v).val.toRingHom =
        CommRingCat.ofHom a.val.toRingHom :=
      Spec.map_injective ((cancel_mono hu.fromSpec).mp (tangentCoordinates_spec x hu hx v))
    exact Subtype.ext (AlgHom.ext fun z => ConcreteCategory.congr_hom eq z)

/-- Evaluation of a uniformizer gives a coordinate taking the constant vector to zero. -/
theorem exists_tangentVelocity (t : Γ(C, U))
    (ht : RingHom.ker (tangentEvaluation x hx) = Ideal.span {t})
    (hn : t ∉ RingHom.ker (tangentEvaluation x hx) ^ 2) :
    ∃ e : TangentPoints c x.val K ≃ K, e (tangentConstant x) = 0 ∧
      ∀ v, ((tangentCoordinates x hu hx v).val t).snd = e v := by
  let := algebraOfHom c U
  let a := Equiv.ofBijective _ (tangentCoordinates_bijective x hu hx)
  exact ⟨a.trans (affineVelocity ht hn), tangentCoordinates_constant x hu hx t, fun _ => rfl⟩

end AlgebraicGeometry.RelPicard
