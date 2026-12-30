/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GenericTensor.FilteredColimit.CoconeLeg
public import Nyll.EtaleFundamentalGroups.Inertia.InvariantBaseChange
public import Nyll.EtaleFundamentalGroups.Inertia.InvariantFlatBaseChange
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkAlgebraColimit
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkHenselian
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkResidue
public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.Category.Ring.Under.Basic
public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Localization.Away.Basic
import StacksFrontier.RingTheory.Invariant.Inertia

/-!
# Principal étale neighborhoods in inertia-fixed algebras

Apply Stacks Tag 0BST to the original prime. For a geometric fiber, contraction
along the second tensor factor identifies the two inertia groups and carries
the condition on the principal open back to the given fiber prime.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
open EtaleFundamentalGroups.StrictHenselian EtaleFundamentalGroups.Inertia

namespace EtaleFundamentalGroups.Inertia

universe u w

/-- Stacks Project, Tag 0BST: for an arbitrary finite group acting on an
arbitrary commutative ring, the inclusion of full invariants into the
inertia invariants is genuinely étale on a principal neighborhood of the
contracted original prime. No domain, normality, noetherian, finite-type,
or maximal-prime assumption is imposed. -/
theorem inertia_invariants_exists_etale_away
    (R : Type u) (G : Type w) [CommRing R] [Group G] [Finite G] [MulSemiringAction G R]
    (q : Ideal R) [q.IsPrime] :
    ∃ f : FixedPoints.subalgebra (FixedPoints.subring R G) R (q.inertia G),
      (f : R) ∉ q ∧ Algebra.Etale (FixedPoints.subring R G) (Localization.Away f) := by
  obtain ⟨g, hg, etale⟩ :=
    MulSemiringAction.exists_etale_away_fixedPoints_inertia (G := G) q
  exact ⟨⟨g.val, g.property⟩, hg, etale⟩

/-- On the geometric fiber, choose the principal open at the contracted prime. -/
theorem invariantGeometricFiber_exists_etale_inertiaNeighborhood
    (R : Type u) (G : Type w) [CommRing R] [Group G] [Finite G] [MulSemiringAction G R]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (φ : FixedPoints.subring R G →+* Ω) :
    let B : CommRingCat.{u} := CommRingCat.of (FixedPoints.subring R G)
    let ψ : B →+* Ω := φ
    let A : Under B := (geometricStalkSmallAlgebraCocone ψ).pt
    let : Algebra B A := EtaleFundamentalGroups.underCommRingCatAlgebra A
    let : HenselianLocalRing A :=
      geometricStalk_henselianLocalRing (Spec.map (CommRingCat.ofHom ψ))
    let : IsSepClosed (IsLocalRing.ResidueField A) :=
      geometricStalk_residueField_isSepClosed (Spec.map (CommRingCat.ofHom ψ))
    let T := A ⊗[B] R
    let : MulSemiringAction G T := baseChangeAction B A R G
    let : SMulCommClass G A T := baseChangeAction_smulCommClass B A R G
    ∀ q : (IsLocalRing.maximalIdeal A).primesOver T,
      ∃ f : FixedPoints.subalgebra B R (q.val.inertia G),
        f ∉ (PrimeSpectrum.comap
          ((Algebra.TensorProduct.includeRight (R := B) (A := A) (B := R)).toRingHom.comp
            (FixedPoints.subalgebra B R (q.val.inertia G)).val.toRingHom)
          ⟨q.val, inferInstance⟩).asIdeal ∧ Algebra.Etale B (Localization.Away f) := by
  intro B ψ A actualAlgebra actualHenselian actualResidue T actualAction actualComm q
  let i : R →+* T := (Algebra.TensorProduct.includeRight (R := B) (A := A) (B := R)).toRingHom
  let p := q.val.comap i
  have : p.IsPrime := Ideal.IsPrime.comap _
  have inertia : p.inertia G = q.val.inertia G := inertia_comap_includeRight B A R G q.val
  rw [← inertia]
  obtain ⟨f, hf, etale⟩ := inertia_invariants_exists_etale_away R G p
  exact ⟨f, hf, etale⟩

end EtaleFundamentalGroups.Inertia
