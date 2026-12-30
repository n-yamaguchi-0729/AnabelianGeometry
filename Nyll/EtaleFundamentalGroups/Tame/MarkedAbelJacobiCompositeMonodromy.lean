/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Tame.MarkedAbelJacobiUnitPath
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedComposition

/-! # The actual Abel–Jacobi map on open-curve monodromy -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory Limits
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups.Tame
open GoodReductionJacobian GoodReductionJacobian.RelativeGroupLaw NeronModelInfra

namespace AnabelianGeometry.GeometricFundamentalGroup

variable {R K L : Type} [CommRing R] [Field K] [IsSepClosed K] [CharZero K] [Algebra R K]
  [Field L] [IsSepClosed L]
  {C J U : Scheme} (c : C ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 c]
  {j : J ⟶ Spec (.of R)} [IsProper j] [Smooth j] [GeometricallyConnected j]
  (G : RelativeGroupLaw R j)
  (mark : SchemeHomOver (𝟙 (Spec (.of R))) c) (aj : SchemeHomOver c j)
  (haj : mark.val ≫ aj.val = (G.one (𝟙 (Spec (.of R)))).val)
  [IsIntegral U] [IsIntegral (Limits.pullback c (Spec.algebraMap R K))]
  (i : U ⟶ Limits.pullback c (Spec.algebraMap R K)) [IsOpenImmersion i]
  (x : Spec (.of L) ⟶ U)

local notation "b" => Spec.algebraMap R K
local notation "a" => properFamilyFiberMap c j aj.val aj.property b
local notation "m" => markedProperFiberPoint c mark b
local notation "u" => Subtype.val (RelativeGroupLaw.one (RelativeGroupLaw.baseChange b G)
  (𝟙 (Spec (CommRingCat.of K))))

/-- The actual marked Abel–Jacobi map evaluated on a geometric representative
agrees with the pointed étale map of the composite open inclusion. -/
theorem tameGenericMarkedAbelJacobiHom_mk_composite
    (path : fiber (x ≫ i) ≅ fiber m)
    (β : fiber (x ≫ (i ≫ a)) ≅ fiber u) (g : π₁ᵉᵗ(x)) :
    let e := tameProjectionEquivOfCharZero (Limits.pullback.snd c b) i x
    (@tameGenericMarkedAbelJacobiHom R K _ _ _ _ C J c _ j G mark aj haj
      U _ _ L _ _ i _ x (x ≫ i) rfl path) (e g) =
      β.conjAut (fundamentalGroupHom (i ≫ a) x g) := by
  intro e
  let h := Category.assoc x i a
  let t : fiber ((x ≫ i) ≫ a) ≅ fiber u := eqToIso (congrArg fiber h) ≪≫ β
  have hA := tameGenericMarkedAbelJacobiHom_eq_of_unitPath
    c G mark aj haj i x (x ≫ i) rfl path t (e g)
  let B := fundamentalGroupHom i x
  have hA' : _ = t.conjAut (fundamentalGroupHom a (x ≫ i) (B (e.symm (e g)))) := hA
  rw [e.symm_apply_apply] at hA'
  have hC := fundamentalGroupHom_comp_of_eq i a (i ≫ a) rfl x h g
  have hCast {y y' : Spec (.of L) ⟶ Limits.pullback j b} (he : y = y') (d : π₁ᵉᵗ(y)) :
      (eqToIso (congrArg fiber he)).conjAut d = he ▸ d := by
    subst y'
    rfl
  refine hA'.trans ?_
  change (eqToIso (congrArg fiber h) ≪≫ β).conjAut
    (fundamentalGroupHom a (x ≫ i) (B g)) = _
  rw [Iso.trans_conjAut]
  exact congrArg β.conjAut ((hCast h _).trans hC)

end AnabelianGeometry.GeometricFundamentalGroup
