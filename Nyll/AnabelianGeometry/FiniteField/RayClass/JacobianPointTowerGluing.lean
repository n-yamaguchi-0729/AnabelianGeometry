/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.JacobianFinitePointDescent
public import Nyll.ProCGroups.GroupTheory.EquivalenceOfSurjectiveFamilies
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Gluing Jacobian point isomorphisms along finite coefficient fields -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry.GeneralizedJacobian

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

/-- The finite-stage maps of points are induced by the original morphism
of spectra of intermediate fields. -/
def intermediateFieldPointInclusion {E F : IntermediateField k L} (h : E ≤ F) :
    Over.mk (Spec.algebraMap k F) ⟶ Over.mk (Spec.algebraMap k E) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom))
    (by
      change Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k E)) = _
      rw [← Spec.map_comp]
      rfl)

/-- Point restriction along two coefficient inclusions is the composite restriction. -/
@[reassoc]
theorem intermediateFieldPointMap_comp_inclusion {E F : IntermediateField k L} (h : E ≤ F) :
    intermediateFieldPointMap F ≫ intermediateFieldPointInclusion h =
      intermediateFieldPointMap E := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom F.val.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom) =
    Spec.map (CommRingCat.ofHom E.val.toRingHom)
  rw [← Spec.map_comp]
  rfl

private theorem existsUnique_of_groupPointTower
    (G H : CommGrp (Over (Spec (.of k))))
    (ψ : ∀ (E : IntermediateField k L), FiniteDimensional k E →
      (Over.mk (Spec.algebraMap k E) ⟶ G.X) ≃* (Over.mk (Spec.algebraMap k E) ⟶ H.X))
    (hψ : ∀ (E F : IntermediateField k L) (hE : FiniteDimensional k E)
        (hF : FiniteDimensional k F) (h : E ≤ F) (P : Over.mk (Spec.algebraMap k E) ⟶ G.X),
      ψ F hF (intermediateFieldPointInclusion h ≫ P) =
        intermediateFieldPointInclusion h ≫ ψ E hE P)
    (hG : ∀ P : Over.mk (Spec.algebraMap k L) ⟶ G.X,
      ∃ (E : IntermediateField k L) (_ : FiniteDimensional k E)
        (Q : Over.mk (Spec.algebraMap k E) ⟶ G.X),
        intermediateFieldPointMap E ≫ Q = P)
    (hH : ∀ P : Over.mk (Spec.algebraMap k L) ⟶ H.X,
      ∃ (E : IntermediateField k L) (_ : FiniteDimensional k E)
        (Q : Over.mk (Spec.algebraMap k E) ⟶ H.X),
        intermediateFieldPointMap E ≫ Q = P) :
    ∃! Ψ : (Over.mk (Spec.algebraMap k L) ⟶ G.X) ≃* (Over.mk (Spec.algebraMap k L) ⟶ H.X),
      ∀ (E : IntermediateField k L) (hE : FiniteDimensional k E)
        (P : Over.mk (Spec.algebraMap k E) ⟶ G.X),
        Ψ (intermediateFieldPointMap E ≫ P) = intermediateFieldPointMap E ≫ ψ E hE P := by
  let I := {E : IntermediateField k L // FiniteDimensional k E}
  let A (E : I) := Over.mk (Spec.algebraMap k E.val) ⟶ G.X
  let f (E : I) : A E →* (Over.mk (Spec.algebraMap k L) ⟶ G.X) :=
    intermediateFieldGroupPointHom G E.val
  let g (E : I) : A E →* (Over.mk (Spec.algebraMap k L) ⟶ H.X) :=
    (intermediateFieldGroupPointHom H E.val).comp (ψ E.val E.property).toMonoidHom
  have coverF (P : Over.mk (Spec.algebraMap k L) ⟶ G.X) : ∃ E P', f E P' = P := by
    obtain ⟨E, hE, Q, hQ⟩ := hG P
    exact ⟨⟨E, hE⟩, Q, hQ⟩
  have coverG (P : Over.mk (Spec.algebraMap k L) ⟶ H.X) : ∃ E P', g E P' = P := by
    obtain ⟨E, hE, Q, hQ⟩ := hH P
    refine ⟨⟨E, hE⟩, (ψ E hE).symm Q, ?_⟩
    exact (congrArg (intermediateFieldPointMap E ≫ ·) ((ψ E hE).apply_symm_apply Q)).trans hQ
  have upper (E F : I) : ∃ M : I, E.val ≤ M.val ∧ F.val ≤ M.val :=
    ⟨⟨E.val ⊔ F.val, @IntermediateField.finiteDimensional_sup k L _ _ _ E.val F.val
      E.property F.property⟩, le_sup_left, le_sup_right⟩
  have move (E F : I) (h : E.val ≤ F.val) (P : A E) :
      f F (intermediateFieldPointInclusion h ≫ P) = f E P ∧
      g F (intermediateFieldPointInclusion h ≫ P) = g E P := by
    constructor
    · exact intermediateFieldPointMap_comp_inclusion_assoc h P
    · change intermediateFieldPointMap F.val ≫
        ψ F.val F.property (intermediateFieldPointInclusion h ≫ P) = _
      rw [hψ E.val F.val E.property F.property h P]
      exact intermediateFieldPointMap_comp_inclusion_assoc h (ψ E.val E.property P)
  have overlap (E F : I) (P : A E) (Q : A F) : f E P = f F Q ↔ g E P = g F Q := by
    obtain ⟨M, hEM, hFM⟩ := upper E F
    rw [← (move E M hEM P).1, ← (move F M hFM Q).1,
      ← (move E M hEM P).2, ← (move F M hFM Q).2]
    have hf : Function.Injective (f M) := intermediateFieldPointMap_comp_injective M.val
    have hg : Function.Injective (g M) :=
      (intermediateFieldPointMap_comp_injective M.val).comp (ψ M.val M.property).injective
    exact ⟨fun h => congrArg (g M) (hf h), fun h => congrArg (f M) (hg h)⟩
  have common (P Q : Over.mk (Spec.algebraMap k L) ⟶ G.X) :
      ∃ (E : I) (P' Q' : A E), f E P' = P ∧ f E Q' = Q := by
    obtain ⟨E, P', hP⟩ := coverF P
    obtain ⟨F, Q', hQ⟩ := coverF Q
    obtain ⟨M, hEM, hFM⟩ := upper E F
    exact ⟨M, intermediateFieldPointInclusion hEM ≫ P',
      intermediateFieldPointInclusion hFM ≫ Q',
      ((move E M hEM P').1.trans hP), ((move F M hFM Q').1.trans hQ)⟩
  have h := MulEquiv.existsUnique_of_jointlySurjective_fiber_iff f g coverF coverG overlap common
  obtain ⟨Ψ, hΨ, huniq⟩ := h
  exact ⟨Ψ, fun E hE P => hΨ ⟨E, hE⟩ P,
    fun Ψ' hΨ' => huniq Ψ' (fun E P => hΨ' E.val E.property P)⟩

/-- Compatible isomorphisms at every finite intermediate field determine the
unique isomorphism on the Jacobians' points over the algebraic extension. -/
theorem existsUnique_jacobianPointEquiv_of_compatibleStages
    [Algebra.IsAlgebraic k L] {C C' : Scheme.{u}}
    (c : C ⟶ Spec (.of k)) (c' : C' ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    [IsProper c'] [SmoothOfRelativeDimension 1 c'] [GeometricallyIntegral c']
    {d d' : ℕ}
    (D : RelEffCartierDiv c d (𝟙 (Spec (.of k))))
    (D' : RelEffCartierDiv c' d' (𝟙 (Spec (.of k))))
    (ψ : ∀ (E : IntermediateField k L), FiniteDimensional k E →
      (Over.mk (Spec.algebraMap k E) ⟶ (groupScheme c D).X) ≃*
        (Over.mk (Spec.algebraMap k E) ⟶ (groupScheme c' D').X))
    (hψ : ∀ (E F : IntermediateField k L) (hE : FiniteDimensional k E)
        (hF : FiniteDimensional k F) (h : E ≤ F)
        (P : Over.mk (Spec.algebraMap k E) ⟶ (groupScheme c D).X),
      ψ F hF (intermediateFieldPointInclusion h ≫ P) =
        intermediateFieldPointInclusion h ≫ ψ E hE P) :
    ∃! Ψ : (Over.mk (Spec.algebraMap k L) ⟶ (groupScheme c D).X) ≃*
        (Over.mk (Spec.algebraMap k L) ⟶ (groupScheme c' D').X),
      ∀ (E : IntermediateField k L) (hE : FiniteDimensional k E)
        (P : Over.mk (Spec.algebraMap k E) ⟶ (groupScheme c D).X),
        Ψ (intermediateFieldPointMap E ≫ P) = intermediateFieldPointMap E ≫ ψ E hE P :=
  existsUnique_of_groupPointTower (groupScheme c D) (groupScheme c' D') ψ hψ
    (exists_jacobianPoint_finiteIntermediateField c D)
    (exists_jacobianPoint_finiteIntermediateField c' D')

end AlgebraicGeometry.GeneralizedJacobian
