/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.RationalCuspMetabelianNormalizer

/-! # Rational cusp inertia at an aligned arithmetic base point -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.FiniteEtale SchemeTheory
open ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Inertia

attribute [local instance] normalizationCommAlgGaloisAction

variable (k A F K Ω : Type)
  [Field k] [CommRing A] [IsLocalRing A] [IsIntegrallyClosed A]
  [Field F] [Field K] [Field Ω]
  [Algebra k A] [Algebra k F] [Algebra k K] [Algebra k Ω]
  [Algebra A F] [IsFractionRing A F]
  [Algebra F Ω] [Algebra A Ω] [Algebra K Ω]
  [IsScalarTower A F Ω] [IsScalarTower k A Ω]
  [IsScalarTower k F Ω] [IsScalarTower k K Ω]
  [IsGalois F Ω] [IsAlgClosed K] [IsAlgClosure k K]
  [IsSepClosure k K] [IsSepClosure F Ω] [IsSepClosed Ω]
  (Q : Ideal (normalizationCommAlgCat A Ω)) [Q.IsMaximal]
  {X : Scheme} [IsIntegral X]
  (f : X ⟶ Spec (.of k)) (j : Spec (.of F) ⟶ X)

local notation "t" => ξ F Ω ≫ j
local notation "p" => arithmeticFundamentalGroupHom k K f t
local notation "pₘ" => arithmeticMetabelianProjection p

/-- The original cusp inertia image restricted to the marked full geometric metabelian kernel. -/
def nativeRationalCuspMetabelianSubgroup
    (s : Spec (.of Ω) ⟶ X) (hs : s = t) :
    Subgroup (arithmeticMetabelianProjection
      (arithmeticFundamentalGroupHom k K f s)).toMonoidHom.ker := by
  subst s
  let q := fieldSourceAbsoluteGaloisHom F Ω j
  let m := arithmeticMetabelianMk (p).toMonoidHom.ker
  let I := (Q.inertia Gal(Ω/F)).map q.toMonoidHom
  exact (I.map m.toMonoidHom).comap (pₘ).toMonoidHom.ker.subtype

omit [IsLocalRing A] [IsIntegrallyClosed A] [Algebra k A] [Algebra k F] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower k A Ω] [IsScalarTower k F Ω] [IsScalarTower k K Ω]
  [IsGalois F Ω] [IsAlgClosed K] [IsAlgClosure k K] [Q.IsMaximal] [IsIntegral X] in
/-- Changing the description of the base point transports the literal original subgroup. -/
theorem nativeRationalCuspMetabelianSubgroup_eq_transport
    (s : Spec (.of Ω) ⟶ X) (hs : s = t) :
    nativeRationalCuspMetabelianSubgroup k A F K Ω Q f j s hs =
      (hs.symm ▸ nativeRationalCuspMetabelianSubgroup k A F K Ω Q f j t rfl :
        Subgroup (arithmeticMetabelianProjection
          (arithmeticFundamentalGroupHom k K f s)).toMonoidHom.ker) := by
  subst s
  rfl

/-- Every original Galois label has a normalizing lift at the aligned base point. -/
theorem nativeRationalCuspMetabelianSubgroup_normalizingLift
    (r : A →ₐ[k] k) (hr : RingHom.ker r.toRingHom = IsLocalRing.maximalIdeal A)
    (hbase : t ≫ f = ξ k Ω)
    (s : Spec (.of Ω) ⟶ X) (hs : s = t) :
    let p' := arithmeticFundamentalGroupHom k K f s
    let u := arithmeticMetabelianProjection p'
    let I := nativeRationalCuspMetabelianSubgroup k A F K Ω Q f j s hs
    ∀ σ : Gal(K/k), ∃ a, u a = σ ∧ I.map (MulAut.conjNormal a).toMonoidHom = I := by
  subst s
  exact (rationalCusp_metabelian_normalizer_full_image k A F K Ω Q r hr f j hbase).2

end EtaleFundamentalGroups.Inertia
