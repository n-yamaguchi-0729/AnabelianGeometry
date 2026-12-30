/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.SuppliedClosureComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFieldExtensionConjugacy

/-! # Arithmetic base point changes with a prescribed comparison of closures -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

variable {k A B : Type u} [Field k] [Field A] [Field B]
    [Algebra k A] [IsSepClosure k A] [IsSepClosed A]
    [Algebra k B] [IsSepClosure k B] [IsSepClosed B]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω') ⟶ X)

private theorem projection_label (A : Type u) [Field A] [Algebra k A]
    [IsSepClosure k A] [IsSepClosed A] (γ : π₁ᵉᵗ(x)) :
    suppliedGaloisEquivFundamentalGroup k A (arithmeticFundamentalGroupHom k A f x γ) =
      ((nonempty_fiber_iso (x ≫ f) (ξ k A)).some).conjAut (fundamentalGroupHom f x γ) :=
  (suppliedGaloisEquivFundamentalGroup k A).apply_symm_apply _

/-- Adjust a path by lifting the discrepancy on the base through the
surjective arithmetic projection. Thus the chosen isomorphism of closures
acts on the arithmetic quotient exactly. -/
theorem exists_arithmetic_closure_path [ConnectedSpace X] [GeometricallyConnected f]
    (e : A ≃ₐ[k] B) :
    ∃ t : fiber x ≅ fiber y, ∀ γ : π₁ᵉᵗ(x),
      arithmeticFundamentalGroupHom k B f y (continuousConjAut t γ) =
        AlgEquiv.autCongr e (arithmeticFundamentalGroupHom k A f x γ) := by
  let t := (nonempty_fiber_iso x y).some
  let tx := (nonempty_fiber_iso (x ≫ f) (ξ k A)).some
  let ty := (nonempty_fiber_iso (y ≫ f) (ξ k B)).some
  let u := (pullbackFiberIso f x).symm ≪≫ Functor.isoWhiskerLeft (pullback f) t ≪≫
    pullbackFiberIso f y
  let s := u ≪≫ ty
  let r := tx ≪≫ suppliedClosureFieldFiberIso e
  let E := suppliedGaloisEquivFundamentalGroup k B
  let c := Aut.of (s.symm ≪≫ r)
  obtain ⟨z, hz⟩ := arithmeticFundamentalGroupHom_surjective k B f y (E.symm c)
  refine ⟨t ≪≫ z.asIso, fun γ ↦ ?_⟩
  have hc : E (arithmeticFundamentalGroupHom k B f y (continuousConjAut t γ)) =
      s.conjAut (fundamentalGroupHom f x γ) := by
    rw [projection_label]
    unfold s
    rw [Iso.trans_conjAut]
    exact congrArg ty.conjAut (fundamentalGroupHom_conjAut f x y t γ).symm
  have h := continuousConjAut_eq_conj t (t ≪≫ z.asIso) γ
  rw [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans, MulAut.conj_apply] at h
  rw [h, map_mul, map_mul, map_inv]
  change arithmeticFundamentalGroupHom k B f y z * _ *
    (arithmeticFundamentalGroupHom k B f y z)⁻¹ = _
  rw [hz]
  apply E.injective
  rw [map_mul, map_mul, map_inv, E.apply_symm_apply, hc]
  have he := continuousConjAut_eq_conj s r (fundamentalGroupHom f x γ)
  rw [MulAut.conj_apply] at he
  refine he.symm.trans ?_
  change r.conjAut _ = suppliedGaloisEquivFundamentalGroup k B _
  unfold r
  rw [Iso.trans_conjAut, ← suppliedClosureFieldFiberIso_galois, projection_label]

end AlgebraicGeometry.FiniteEtale
