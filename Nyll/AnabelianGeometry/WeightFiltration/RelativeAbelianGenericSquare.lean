/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RelativeCoefficientSpecialization

/-! # Generic abelian specialization along a map of families -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

universe u

private theorem abelianMonodromy_conjAut_eq
    {D : Scheme.{u}} {Ω Λ : Type u} [Field Ω] [Field Λ]
    (x : Spec (.of Ω) ⟶ D) (y : Spec (.of Λ) ⟶ D)
    {A : Type (u + 1)} [CommGroup A] [TopologicalSpace A]
    (r : π₁ᵉᵗ(y) →ₜ* A) (t t' : fiber x ≅ fiber y) (z : π₁ᵉᵗ(x)) :
    r (t.conjAut z) = r (t'.conjAut z) := by
  let a : Aut (fiber y) := Aut.of (t.symm ≪≫ t')
  have ht : t' = t ≪≫ a.asIso := by
    change t' = t ≪≫ t.symm ≪≫ t'
    rw [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  rw [ht]
  rw [Iso.trans_conjAut]
  change r (t.conjAut z) = r (a * t.conjAut z * a⁻¹)
  rw [map_mul, map_mul, map_inv, mul_comm (r a), mul_assoc, mul_inv_cancel, mul_one]

/-- An actual map between models intertwines both generic abelian
specializations whenever their relative abelian lifts commute. -/
theorem genericAbelianSpecialization_natural_of_relative
    {U V X Y : Scheme.{u}} (a : U ⟶ X) (b : V ⟶ Y)
    (f : U ⟶ V) (F : X ⟶ Y) (hF : a ≫ F = f ≫ b)
    {Ω Λ Ξ Θ : Type u} [Field Ω] [Field Λ] [Field Ξ] [Field Θ]
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V)
    (z : Spec (.of Ξ) ⟶ X) (w : Spec (.of Θ) ⟶ Y)
    (s : fiber (x ≫ a) ≅ fiber z) (t : fiber (y ≫ b) ≅ fiber w)
    (u : fiber (x ≫ f) ≅ fiber y) (v : fiber (z ≫ F) ≅ fiber w)
    {A B : Type (u + 1)} [CommGroup A] [CommGroup B]
    [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [T2Space A] [T2Space B]
    (r : π₁ᵉᵗ(z) →ₜ* A) (q : π₁ᵉᵗ(w) →ₜ* B) (e : A →ₜ* B)
    (h : ∀ d : π₁ᵉᵗ(z), q (v.conjAut (fundamentalGroupHom F z d)) = e (r d)) :
    let P := TopologicalAbelianization.lift
      (r.comp ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut s)).comp
        (fundamentalGroupHom a x)))
    let Q := TopologicalAbelianization.lift
      (q.comp ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
        (fundamentalGroupHom b y)))
    let J := TopologicalAbelianization.map
      ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut u)).comp
        (fundamentalGroupHom f x))
    ∀ d, Q (J d) = e (P d) := by
  intro P Q J d
  obtain ⟨g, rfl⟩ := TopologicalAbelianization.surjective_mk π₁ᵉᵗ(x) d
  let k := fundamentalGroupHom f x g
  let G := fundamentalGroupHom b (x ≫ f) k
  let hu : fiber ((x ≫ f) ≫ b) ≅ fiber (y ≫ b) := fiberIsoPushAlong b _ _ u
  let hpt : (x ≫ a) ≫ F = (x ≫ f) ≫ b :=
    (Category.assoc x a F).trans ((congrArg (x ≫ ·) hF).trans (Category.assoc x f b).symm)
  let hs := pointedFiberPathMap F (x ≫ a) z ((x ≫ f) ≫ b) (z ≫ F) hpt rfl s
  have hF₁ := relativePath_comp_of_commuting_square a b f F hF x z s g
  have hF₂ := fundamentalGroupHom_conjAut b (x ≫ f) y u k
  change _ = hs.conjAut G at hF₁
  change hu.conjAut G = _ at hF₂
  change q (t.conjAut (fundamentalGroupHom b y (u.conjAut k))) =
    e (r (s.conjAut (fundamentalGroupHom a x g)))
  rw [← hF₂, ← h]
  rw [hF₁]
  rw [← Iso.trans_conjAut, ← Iso.trans_conjAut]
  exact abelianMonodromy_conjAut_eq _ _ q (hu ≪≫ t) (hs ≪≫ v) G

end AnabelianGeometry.WeightFiltration
