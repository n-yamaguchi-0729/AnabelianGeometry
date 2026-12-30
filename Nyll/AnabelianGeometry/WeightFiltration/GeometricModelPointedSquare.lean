module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedBaseIsomorphism

/-! # Pointed group maps along the two geometric model comparisons -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.WeightFiltration

/-- The two model identifications give the same pointed map as their composite. -/
theorem modelPointedGroupEquiv_commutes
    {Y U V : Scheme} [ConnectedSpace U]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (T : Y ≅ U) (J : Y ≅ V)
    (y : Spec (.of Ω) ⟶ Y) (u : Spec (.of Ω) ⟶ U) (v : Spec (.of Ω) ⟶ V)
    (hT : y ≫ T.hom = u) (hJ : y ≫ J.hom = v)
    (hB : u ≫ (T.symm ≪≫ J).hom = v) (a : π₁ᵉᵗ(y)) :
    namedModelPointedGroupEquiv (T.symm ≪≫ J) u v hB
        (pointedFundamentalGroupHom T.hom y u hT a) =
      pointedFundamentalGroupHom J.hom y v hJ a := by
  let B := T.symm ≪≫ J
  have hcomp : T.hom ≫ B.hom = J.hom := T.hom_inv_id_assoc J.hom
  have hm := DFunLike.congr_fun
    (pointedFundamentalGroupHom_comp T.hom B.hom y u v hT hB) a
  rw [namedModelPointedGroupEquiv_apply]
  refine hm.trans ?_
  have hcongr {f g : Y ⟶ V} (h : f = g) (hf : y ≫ f = v) (hg : y ≫ g = v) :
      pointedFundamentalGroupHom f y v hf a = pointedFundamentalGroupHom g y v hg a := by
    subst g
    rfl
  exact hcongr hcomp _ _

/-- A representative formula on the common source gives the formula for
every element of the original geometric group. -/
theorem modelPointedGroupEquiv_transport_inclusions
    {Y U V X Z : Scheme} [ConnectedSpace Y] [ConnectedSpace U]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (T : Y ≅ U) (J : Y ≅ V) (p : U ⟶ X) (q : V ⟶ Z)
    (y : Spec (.of Ω) ⟶ Y) (u : Spec (.of Ω) ⟶ U) (v : Spec (.of Ω) ⟶ V)
    (hT : y ≫ T.hom = u) (hJ : y ≫ J.hom = v) (hB : u ≫ (T.symm ≪≫ J).hom = v)
    {D : Type*} (m : π₁ᵉᵗ(u ≫ p) → D) (n : π₁ᵉᵗ(v ≫ q) → D)
    (h : ∀ a : π₁ᵉᵗ(y),
      n (fundamentalGroupHom q v (pointedFundamentalGroupHom J.hom y v hJ a)) =
        m (fundamentalGroupHom p u (pointedFundamentalGroupHom T.hom y u hT a)))
    (z : π₁ᵉᵗ(u)) :
    n (fundamentalGroupHom q v (namedModelPointedGroupEquiv (T.symm ≪≫ J) u v hB z)) =
      m (fundamentalGroupHom p u z) := by
  obtain ⟨a, rfl⟩ := (namedModelPointedGroupEquiv T y u hT).surjective z
  change n (fundamentalGroupHom q v (namedModelPointedGroupEquiv (T.symm ≪≫ J) u v hB
    (pointedFundamentalGroupHom T.hom y u hT a))) =
      m (fundamentalGroupHom p u (pointedFundamentalGroupHom T.hom y u hT a))
  rw [modelPointedGroupEquiv_commutes T J y u v hT hJ hB]
  exact h a

end AnabelianGeometry.WeightFiltration
