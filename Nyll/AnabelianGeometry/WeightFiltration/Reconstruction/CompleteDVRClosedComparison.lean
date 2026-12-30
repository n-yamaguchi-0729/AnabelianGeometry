/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ProperClosedTopChart
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.UnmarkedClosedProjection
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRClosedAbelian

/-! # Closed fibre comparison for arbitrary finite étale boundary -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory Limits
open ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

/-- The open attached to an empty scheme of markings is the whole family. -/
theorem open_eq_top_of_emptyBoundary
    {C : Scheme} (I : C.IdealSheafData) (Q : C.Opens)
    (hQ : (Q : Set C) = (I.support : Set C)ᶜ) (h : ¬Nonempty I.subscheme) : Q = ⊤ := by
  apply top_unique
  intro z _
  change z ∈ (Q : Set C)
  rw [hQ, ← I.range_subschemeι]
  rintro ⟨x, _⟩
  exact h ⟨x⟩

/-- A closed chart with the given projection to the relative proper
model is the whole special fibre when the relative boundary is empty. -/
theorem closedChart_isIso_of_eq_top
    {X S T P : Scheme} (c : X ⟶ S) (s : T ⟶ S) [Mono s]
    (Q : X.Opens) (hQ : Q = ⊤) (e : P ≅ pullback c s)
    (j : pullback s (Q.ι ≫ c) ⟶ P)
    (h : pullback.snd s (Q.ι ≫ c) ≫ Q.ι = j ≫ e.hom ≫ pullback.fst c s) :
    IsIso j := by
  subst Q
  have hj : j = properClosedTopChart c s e := by
    apply (cancel_mono e.hom).mp
    apply (cancel_mono (pullback.fst c s)).mp
    rw [Category.assoc j, ← h]
    exact properClosedTopChart_comp_familyProjection c s e
  rw [hj]
  infer_instance

variable {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
  (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [HenselianRing R (IsLocalRing.maximalIdeal R)] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)] [Algebra R L] [IsScalarTower R E L]
  (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
  {C : Scheme} [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
  (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]
  (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)]
  (O : C.Opens) [Nonempty O] (hO : (O : Set C) = (I.support : Set C)ᶜ)

local notation "η" => Spec.algebraMap R L
local notation "s" => Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))

include I hO in
/-- Surjectivity of the prime-to-residue-characteristic abelian projection
for the closed open, including when the marked family is proper. -/
theorem abelianProSigmaMap_completeDVR_closed_surjective
    [ConnectedSpace (pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)]
    [ConnectedSpace (pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      (O.ι ≫ c) : Scheme)]
    {Ω Λ : Type} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ pullback η (O.ι ≫ c))
    (y : Spec (.of Λ) ⟶ pullback s (O.ι ≫ c))
    (sigma : Set ℕ) (hp : p ∉ sigma) :
    Function.Surjective (AbelianProSigmaQuotient.map sigma
      (fundamentalGroupHom (pullback.snd s (O.ι ≫ c)) y)) := by
  by_cases h : Nonempty I.subscheme
  · exact (abelianProSigmaMap_markedCompleteDVR_closed_bijective
      R p c I O hO x y sigma hp).surjective
  let : IsIso O.ι := by
    rw [open_eq_top_of_emptyBoundary I O hO h]
    exact (Scheme.topIso C).isIso_hom
  obtain ⟨B, hB⟩ := exists_properComplete_closedProjectionEquiv (↥R) (O.ι ≫ c) y
  intro z
  obtain ⟨u, rfl⟩ := AbelianProSigmaQuotient.surjective_mk sigma _ z
  obtain ⟨v, rfl⟩ := B.surjective u
  refine ⟨AbelianProSigmaQuotient.mk sigma _ v, ?_⟩
  rw [AbelianProSigmaQuotient.map_apply_mk, hB]

end AnabelianGeometry.WeightFiltration
