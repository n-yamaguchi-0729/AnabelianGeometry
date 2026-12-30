/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryRangeGaloisAction
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# From the two recognition directions to one peripheral correspondence

The inverse marked isomorphism supplies the reverse recognition direction. Injectivity of
the actual boundary labels makes the two selected maps inverse; no prospective bijection is
an input. The same original group isomorphism then transports normalizers of any
corresponding conjugate inertia groups.
-/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.CuspidalInertia

/-- Recognizing every labelled subgroup in both directions constructs the
unique boundary bijection retaining the original group isomorphism. -/
theorem exists_unique_boundaryRange_equiv_of_bidirectional
    {S T G H : Type*} [Group G] [Group H]
    (I : S → Subgroup G) (J : T → Subgroup H)
    (hI : Function.Injective I) (hJ : Function.Injective J)
    (e : G ≃* H)
    (hforward : ∀ s, ∃ t, (I s).map e.toMonoidHom = J t)
    (hbackward : ∀ t, ∃ s, (J t).map e.symm.toMonoidHom = I s) :
    ∃! τ : S ≃ T, ∀ s, (I s).map e.toMonoidHom = J (τ s) := by
  classical
  choose f hf using hforward
  choose g hg using hbackward
  have hg' (t : T) : (I (g t)).map e.toMonoidHom = J t :=
    (Subgroup.map_symm_eq_iff_map_eq (I (g t)) (e := e)).mp (hg t)
  have hleft : Function.LeftInverse g f := by
    intro s
    apply hI
    apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
    exact (hg' (f s)).trans (hf s).symm
  have hright : Function.RightInverse g f := by
    intro t
    apply hJ
    exact (hf (g t)).symm.trans (hg' t)
  let τ : S ≃ T := ⟨f, g, hleft, hright⟩
  refine ⟨τ, hf, ?_⟩
  intro τ' hτ'
  apply Equiv.ext
  intro s
  apply hJ
  exact (hτ' s).symm.trans (hf s)

/-- Corresponding conjugate inertia groups have corresponding conjugate
normalizers under the same original isomorphism. -/
theorem normalizer_map_eq_of_conjugate_image
    {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (I : Subgroup G) (J : Subgroup H) (a : H)
    (hI : I.map e.toMonoidHom = J.map (MulAut.conj a).toMonoidHom) :
    (Subgroup.normalizer (I : Set G)).map e.toMonoidHom =
      (Subgroup.normalizer (J : Set H)).map (MulAut.conj a).toMonoidHom := by
  rw [Subgroup.map_normalizer_eq_of_bijective I e.bijective, hI,
    Subgroup.map_normalizer_eq_of_bijective J (MulAut.conj a).bijective]

end AnabelianGeometry.CuspidalInertia
