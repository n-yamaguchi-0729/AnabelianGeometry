/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking
public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteGenericGaloisPointedSquare
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion

/-! # Repointing a closed model to its original aligned generic marking -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EtaleFundamentalGroups.Inertia

namespace EtaleFundamentalGroups.Tame

/-- The original aligned generic point is obtained from the canonical generic
point of the closed model by an actual isomorphism of their point fields. -/
theorem exists_markedClosedGenericPoint_repointing
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
    {X U : Scheme} [IsIntegral X] [IsIntegral U] (f : X ⟶ Spec (.of k)) :
    let V := pullback (Spec.algebraMap k κ) f
    ∀ [IsIntegral V] (J : U ≅ V) (M : TameGenericMarking k κ f),
    let Ω := SeparableClosure X.functionField
    let _ : Algebra V.functionField Ω := M.fieldAlgebra
    let y := V.genericExtensionMorphism Ω
    let Λ := SeparableClosure U.functionField
    let x := U.genericExtensionMorphism Λ
    ∃ e : Λ ≃+* Ω, Spec.map (CommRingCat.ofHom e.toRingHom) ≫ (x ≫ J.hom) = y := by
  intro V hV J M Ω hVAlg y Λ x
  let _ : IsSepClosure V.functionField Ω := M.geometricClosure
  let a := J.inv.functionFieldRingEquivOfIsOpenImmersion
  let _ : Algebra U.functionField Ω := ((algebraMap V.functionField Ω).comp a.toRingHom).toAlgebra
  have hField : (algebraMap U.functionField Ω).comp a.symm.toRingHom =
      (RingEquiv.refl Ω).toRingHom.comp (algebraMap V.functionField Ω) := by
    apply RingHom.ext
    intro z
    exact congrArg (algebraMap V.functionField Ω) (a.apply_symm_apply z)
  let _ : Algebra.IsSeparable U.functionField Ω :=
    Algebra.IsSeparable.of_equiv_equiv a.symm (RingEquiv.refl Ω) hField
  let _ : IsSepClosure U.functionField Ω := ⟨inferInstance, inferInstance⟩
  let e : Λ ≃ₐ[U.functionField] Ω := IsSepClosure.equiv U.functionField Λ Ω
  have hx : Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ x =
      U.genericExtensionMorphism Ω := by
    change Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫
      (Spec.algebraMap U.functionField Λ ≫ U.fromSpecStalk (genericPoint U)) =
        Spec.algebraMap U.functionField Ω ≫ U.fromSpecStalk (genericPoint U)
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun g : U.functionField →+* Ω =>
      Spec.map (CommRingCat.ofHom g) ≫ U.fromSpecStalk (genericPoint U))
      (RingHom.ext e.commutes)
  have hy := genericExtensionMorphism_comp_of_ambientMap J.inv
    J.inv.denseRange_of_isOpenImmersion Ω rfl
  refine ⟨e.toRingEquiv, ?_⟩
  rw [← Category.assoc, hx, ← hy, Category.assoc, J.inv_hom_id, Category.comp_id]

end EtaleFundamentalGroups.Tame
