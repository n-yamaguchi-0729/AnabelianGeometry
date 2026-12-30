/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Residues.Basic
public import Nyll.AlgebraicCurves.Differentials.Maps.Maps
public import Nyll.AlgebraicCurves.Cohomology.Cech.Maps

/-! # Residue compatibility of pullback and transfer -/

@[expose] public section

namespace AlgebraicCurve

section

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

/-- Residue compatibility can be stated directly for a family of fibres,
a pullback of forms and a transfer of functions. An embedding and an
algebra tower give two presentations of the same condition. -/
def ResidueAdjunction
    [HasCanonicalLocalResidueKStar K F] [HasCanonicalLocalResidueKStar K F']
    (fibres : Place K F → Finset (Place K F')) (pull : Ω[F⁄K] → Ω[F'⁄K]) (transfer : F' → F) :
    Prop :=
  ∀ v ω f, (∑ w ∈ fibres v, kaehlerResidueTerm (pull ω) (diagonalHom K F' f) w) =
    kaehlerResidueTerm ω (diagonalHom K F (transfer f)) v

/-- The residue identity over each fibre. -/
def FibreResidueIdentityAlong [HasPrincipalDivisors K F']
    [HasCanonicalLocalResidueKStar K F] [HasCanonicalLocalResidueKStar K F']
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) : Prop :=
  ResidueAdjunction (Place.fiberAlong φ hφ) (Differential.pullbackAlong φ) (traceFunAlong φ)

theorem kaehlerResidueTerm_smul_diagonal [HasCanonicalLocalResidueKStar K F]
    [Nontrivial Ω[F⁄K]] (g : F) (ω : Ω[F⁄K]) (f : F) (v : Place K F) [v.DCoordGenerates] :
    kaehlerResidueTerm (g • ω) (diagonalHom K F f) v =
      kaehlerResidueTerm ω (diagonalHom K F (g * f)) v := by
  change Algebra.trace K v.ResidueField (v.localResidue (f * v.differentialCoeff (g • ω))) =
    Algebra.trace K v.ResidueField (v.localResidue (g * f * v.differentialCoeff ω))
  rw [v.differentialCoeff_smul, ← mul_assoc, mul_comm f]

end

/-- A single finite domain upstairs can be partitioned along either restriction
map, as long as it is the full inverse image of the selected places. -/
theorem FibreResidueIdentityAlong.sum_over
    {K F R : Type*} [Field K] [Field F] [Field R] [Algebra K F] [Algebra K R]
    [HasPrincipalDivisors K R] [HasCanonicalLocalResidueKStar K F]
    [HasCanonicalLocalResidueKStar K R] {φ : F →ₐ[K] R} {hφ : φ.toRingHom.IsIntegral}
    (h : FibreResidueIdentityAlong φ hφ) (S : Finset (Place K F)) (T : Finset (Place K R))
    (full : ∀ w, w ∈ T ↔ w.restrictAlong φ hφ ∈ S) (ω : Ω[F⁄K]) (a : R) :
    ∑ w ∈ T, kaehlerResidueTerm (Differential.pullbackAlong φ ω) (diagonalHom K R a) w =
      ∑ v ∈ S, kaehlerResidueTerm ω (diagonalHom K F (traceFunAlong φ a)) v := by
  classical
  have maps : ∀ w ∈ T, Place.restrictAlong φ hφ w ∈ S := fun w => (full w).mp
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  refine Finset.sum_congr rfl fun v hv => ?_
  have fiber : T.filter (fun w => w.restrictAlong φ hφ = v) = Place.fiberAlong φ hφ v := by
    ext w
    rw [Finset.mem_filter, full, Place.mem_fiberAlong]
    exact ⟨And.right, fun e => ⟨e.symm ▸ hv, e⟩⟩
  rw [fiber, h v ω a]

end AlgebraicCurve
