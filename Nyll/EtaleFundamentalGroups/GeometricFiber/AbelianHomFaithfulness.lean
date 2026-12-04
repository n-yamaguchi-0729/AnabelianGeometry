/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Geometry.Torsion.MorphismTorsionDetection
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverEndomorphism
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianMultiplicationCover
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawSchemeNsmulCompEqCompSchemeNsmul

/-!
# Faithfulness of the actual pointed fundamental group of an abelian variety

An actual group endomorphism inducing the identity on the fundamental group
at the identity section fixes every multiplication-cover fiber point.
Torsion detection then proves that the original scheme endomorphism is the
identity. The proof retains the canonical pointed map and the original
multiplication covers throughout.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale NeronModelInfra
open CategoryTheory.PreGaloisCategory
open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
open RelativeGroupLaw_schemeNsmul_comp_eq_comp_schemeNsmul_of_hom.S17Glue

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

/-- A group endomorphism of an abelian variety in characteristic zero is the
identity if its original canonical pointed fundamental-group map is the identity. -/
theorem hom_eq_id_of_pointedFundamentalGroupHom_eq_id
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {A : Scheme.{u}} (f : A ⟶ Spec (.of K))
    [IsProper f] [Smooth f] [GeometricallyConnected f]
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    (φ : SchemeHomOver f f) (hφ : IsHom L L φ)
    (hπ : pointedFundamentalGroupHom φ.1 (L.one (𝟙 (Spec (.of K)))).1
        (L.one (𝟙 (Spec (.of K)))).1 (congrArg Subtype.val (hφ.one (𝟙 _))) =
      ContinuousMonoidHom.id π₁ᵉᵗ((L.one (𝟙 (Spec (.of K)))).1)) :
    φ = NeronModelInfra.schemeHomOverId f := by
  have : ConnectedSpace A := GeometricallyConnected.connectedSpace f f.isOpenMap
  obtain ⟨d, hd⟩ := L.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  have : SmoothOfRelativeDimension d f := hd
  apply hom_eq_id_of_fixes_all_torsion K f L hc d φ hφ
  intro n hn x hx
  let n' : ℕ+ := ⟨n, Nat.pos_of_ne_zero hn⟩
  let W : FiniteEtale A := L.multiplicationCover hc n'
  have : IsConnected W := L.isConnected_multiplicationCover hc n'
  let e : Spec (.of K) ⟶ A := (L.one (𝟙 (Spec (.of K)))).1
  have he : e ≫ φ.1 = e := congrArg Subtype.val (hφ.one (𝟙 _))
  have hmul : φ.1 ≫ W.hom = W.hom ≫ φ.1 :=
    ((L.schemeNsmul_comp_eq_comp_schemeNsmul_of_hom L φ hφ).2.2 n).symm
  have heN : e ≫ W.hom = e := by
    change (L.one (𝟙 (Spec (.of K)))).1 ≫ L.schemeNsmul n = _
    rw [← nsmul_coe_eq_comp_schemeNsmul, L.nsmul_unit]
  have hxN : x.1 ≫ W.hom = e := by
    change x.1 ≫ L.schemeNsmul n = _
    rw [← nsmul_coe_eq_comp_schemeNsmul]
    exact congrArg Subtype.val hx
  apply Subtype.ext
  exact coverMap_fixes_all_lifts_of_pointedFundamentalGroupHom_eq_id φ.1 e he hπ
    W φ.1 hmul e heN he x.1 hxN

end GoodReductionJacobian.RelativeGroupLaw
