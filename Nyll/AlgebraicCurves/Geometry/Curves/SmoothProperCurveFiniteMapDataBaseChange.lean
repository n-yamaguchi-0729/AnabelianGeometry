/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.SchemeTheory.Modules.Functoriality.AffinePullbackSections
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Scalar extension of the two reciprocal charts and their level algebras -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.SmoothProperCurve

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    (ε : SchemeHomOver (𝟙 _) c) (A : Type u) [CommRing A] [Algebra R A]

theorem isPullback_sectionBaseChange :
    IsPullback (sectionBaseChange A ε).val (specMap R A) (pullback.fst c (specMap R A)) ε.val := by
  have outer : IsPullback (specMap R A) ((sectionBaseChange A ε).val ≫ baseChange R c A)
      (ε.val ≫ c) (specMap R A) := by
    rw [ε.property, show (sectionBaseChange A ε).val ≫ baseChange R c A = 𝟙 _ from
      (sectionBaseChange A ε).property]
    exact IsPullback.id_vert _
  exact (IsPullback.of_bot outer (sectionBaseChange_coe_fst A ε).symm
    (IsPullback.of_hasPullback c (specMap R A))).flip

theorem range_sectionBaseChange :
    Set.range (sectionBaseChange A ε).val.base =
      (pullback.fst c (specMap R A)).base ⁻¹' Set.range ε.val.base := by
  let e := (isPullback_sectionBaseChange ε A).isoPullback
  change Set.range (sectionBaseChange A ε).val =
    (pullback.fst c (specMap R A)) ⁻¹' Set.range ε.val
  rw [← Scheme.Pullback.range_fst, ← (isPullback_sectionBaseChange ε A).isoPullback_hom_fst]
  change Set.range (pullback.fst (pullback.fst c (specMap R A)) ε.val ∘ e.hom) = _
  erw [Set.range_comp, Set.range_eq_univ.mpr e.hom.homeomorph.surjective, Set.image_univ]

namespace FiniteMapData

variable {ε} (F : FiniteMapData c ε)

section
variable (B : Type u) [CommRing B] [Algebra R B]

theorem isAffineOpen_preimage_U : IsAffineOpen ((pullback.fst c (specMap R B)) ⁻¹ᵁ F.U) :=
  (F.atlas.pullback c B).isAffineOpen_U1

theorem isAffineOpen_preimage_V : IsAffineOpen ((pullback.fst c (specMap R B)) ⁻¹ᵁ F.V) :=
  (F.atlas.pullback c B).isAffineOpen_U0

theorem preimage_U_sup_preimage_V :
    (pullback.fst c (specMap R B)) ⁻¹ᵁ F.U ⊔ (pullback.fst c (specMap R B)) ⁻¹ᵁ F.V = ⊤ :=
  (sup_comm _ _).trans (F.atlas.pullback c B).sup_eq_top

theorem mem_preimage_U_iff (x : ↑(pullback c (specMap R B))) :
    x ∈ (pullback.fst c (specMap R B)) ⁻¹ᵁ F.U ↔
      x ∉ Set.range (sectionBaseChange B ε).val.base := by
  rw [range_sectionBaseChange]
  exact F.mem_U_iff _

theorem preimage_U_inf_preimage_V_eq_basicOpen_f :
    (pullback.fst c (specMap R B)) ⁻¹ᵁ F.U ⊓ (pullback.fst c (specMap R B)) ⁻¹ᵁ F.V =
    (pullback c (specMap R B)).basicOpen (((pullback.fst c (specMap R B)).app F.U).hom F.f) :=
  (congrArg (fun W => (pullback.fst c (specMap R B)) ⁻¹ᵁ W) F.overlap.1).trans
    (Scheme.preimage_basicOpen _ _)

theorem preimage_U_inf_preimage_V_eq_basicOpen_g :
    (pullback.fst c (specMap R B)) ⁻¹ᵁ F.U ⊓ (pullback.fst c (specMap R B)) ⁻¹ᵁ F.V =
    (pullback c (specMap R B)).basicOpen (((pullback.fst c (specMap R B)).app F.V).hom F.g) :=
  (congrArg (fun W => (pullback.fst c (specMap R B)) ⁻¹ᵁ W) F.inf_eq_basicOpen_g).trans
    (Scheme.preimage_basicOpen _ _)

theorem res_app_f_mul_res_app_g :
    let p := pullback.fst c (specMap R B)
    let D := pullback c (specMap R B)
    (D.presheaf.map (homOfLE (inf_le_left : p ⁻¹ᵁ F.U ⊓ p ⁻¹ᵁ F.V ≤ p ⁻¹ᵁ F.U)).op).hom
        ((p.app F.U).hom F.f) *
      (D.presheaf.map (homOfLE (inf_le_right : p ⁻¹ᵁ F.U ⊓ p ⁻¹ᵁ F.V ≤ p ⁻¹ᵁ F.V)).op).hom
        ((p.app F.V).hom F.g) = 1 := by
  intro p D
  have eq := congrArg (p.app (F.U ⊓ F.V)).hom F.res_f_mul_res_g
  rw [map_mul, map_one] at eq
  exact (congrArg₂ (· * ·)
    (ConcreteCategory.congr_hom (p.naturality (homOfLE
      (inf_le_left : F.U ⊓ F.V ≤ F.U)).op) F.f).symm
    (ConcreteCategory.congr_hom (p.naturality (homOfLE
      (inf_le_right : F.U ⊓ F.V ≤ F.V)).op) F.g).symm).trans eq

end

theorem extendFinite {U : C.Opens} (aff : IsAffineOpen U) (x : Γ(C, U))
    (hx : finiteCoordinate c x) :
    finiteCoordinate (baseChange R c A) (((pullback.fst c (specMap R A)).app U).hom x) := by
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom c U
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom (baseChange R c A)
    ((pullback.fst c (specMap R A)) ⁻¹ᵁ U)
  obtain ⟨e, he⟩ := Scheme.exists_algEquiv_tensor_sections_pullback_fst_preimage_of_isAffineOpen
    c U aff A
  have eq : Polynomial.aeval (((pullback.fst c (specMap R A)).app U).hom x) =
      e.toAlgHom.comp (Polynomial.aeval ((1 : A) ⊗ₜ[R] x)) := by
    apply Polynomial.algHom_ext
    rw [Polynomial.aeval_X, AlgHom.comp_apply, Polynomial.aeval_X]
    exact (he x).symm
  change (Polynomial.aeval (((pullback.fst c (specMap R A)).app U).hom x) :
    Polynomial A →ₐ[A] _).toRingHom.Finite
  rw [eq]
  exact e.toRingEquiv.finite.comp (polynomialFinite A x hx)

variable (B : Type u) [CommRing B] [Algebra R B]

private theorem compareLevel (S : Type u) [CommRing S] [Algebra B S]
    [Algebra R S] [IsScalarTower R B S] (s : S) :
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom c F.U
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom (baseChange R c B)
      ((pullback.fst c (specMap R B)) ⁻¹ᵁ F.U)
    Nonempty (coordinateLevel (baseChange R c B)
      (((pullback.fst c (specMap R B)).app F.U).hom F.f) s ≃ₐ[S] coordinateLevel c F.f s) := by
  intro U V
  obtain ⟨e, he⟩ := Scheme.exists_algEquiv_tensor_sections_pullback_fst_preimage_of_isAffineOpen
    c F.U F.isAffineOpen_U B
  let t := (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) e.symm).trans
    (Algebra.TensorProduct.cancelBaseChange R B S S Γ(C, F.U))
  have gen : t ((1 : S) ⊗ₜ[B] ((pullback.fst c (specMap R B)).app F.U).hom F.f) =
      (1 : S) ⊗ₜ[R] F.f := by
    rw [← he]
    change Algebra.TensorProduct.cancelBaseChange R B S S Γ(C, F.U)
      ((1 : S) ⊗ₜ[B] e.symm (e ((1 : B) ⊗ₜ[R] F.f))) = _
    rw [e.symm_apply_apply, Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
  refine ⟨Ideal.quotientEquivAlg _ _ t ?_⟩
  erw [Ideal.map_span, Set.image_singleton, map_sub, gen]
  exact congrArg (fun y => Ideal.span {(1 : S) ⊗ₜ[R] F.f - y}) (t.commutes s).symm

/-- Transport the finite map and its reciprocal charts along base change. -/
def baseChangeData : FiniteMapData (baseChange R c B) (sectionBaseChange B ε) where
  atlas := F.atlas.pullback c B
  outside := Set.ext (F.mem_preimage_U_iff B)
  f := ((pullback.fst c (specMap R B)).app F.U).hom F.f
  g := ((pullback.fst c (specMap R B)).app F.V).hom F.g
  overlap := ⟨F.preimage_U_inf_preimage_V_eq_basicOpen_f B,
    (F.preimage_U_inf_preimage_V_eq_basicOpen_f B).symm.trans
      (F.preimage_U_inf_preimage_V_eq_basicOpen_g B)⟩
  res_f_mul_res_g := F.res_app_f_mul_res_app_g B
  finitePair := ⟨extendFinite B F.isAffineOpen_U F.f F.finite_f,
    extendFinite B F.isAffineOpen_V F.g F.finite_g⟩
  m := F.m
  rank := fun S _ _ _ s => by
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom (baseChange R c B)
      ((pullback.fst c (specMap R B)) ⁻¹ᵁ F.U)
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom c F.U
    let _ : Algebra R S := ((algebraMap B S).comp (algebraMap R B)).toAlgebra
    have : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨e⟩ := F.compareLevel B S s
    obtain ⟨fin, free, dim⟩ := F.levelSet_free S s
    exact ⟨Module.Finite.equiv e.symm.toLinearEquiv, Module.Free.of_equiv e.symm.toLinearEquiv,
      e.toLinearEquiv.finrank_eq.trans dim⟩

theorem exists_baseChange :
    ∃ G : FiniteMapData (baseChange R c B) (sectionBaseChange B ε),
      G.U = (pullback.fst c (specMap R B)) ⁻¹ᵁ F.U ∧
      G.V = (pullback.fst c (specMap R B)) ⁻¹ᵁ F.V ∧ G.m = F.m ∧
      (IsLocalRing R → Module.Finite R B → F.LevelSetsGenericallyEtale →
        G.LevelSetsGenericallyEtale) := by
  refine ⟨F.baseChangeData B, rfl, rfl, rfl, ?_⟩
  rintro loc fin ⟨d, ⟨j, unit⟩, etale⟩
  refine ⟨d.map (algebraMap R B), ⟨j, by rw [Polynomial.coeff_map]; exact unit.map _⟩, ?_⟩
  intro S _ _ _ _ s hs
  let _ : Algebra R S := ((algebraMap B S).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsLocalRing B := RingHom.domain_isLocalRing (algebraMap B S)
  have : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  have : IsLocalHom (algebraMap R B) := by
    apply ((IsLocalRing.local_hom_tfae (algebraMap R B)).out 5 1).mp
    exact IsLocalRing.eq_maximalIdeal
      (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) (IsLocalRing.maximalIdeal B))
  have : IsLocalHom (algebraMap R S) :=
    RingHom.isLocalHom_comp (algebraMap B S) (algebraMap R B)
  have good : IsUnit (Polynomial.aeval s d) := by
    rwa [Polynomial.aeval_map_algebraMap] at hs
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom c F.U
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom (baseChange R c B)
    ((pullback.fst c (specMap R B)) ⁻¹ᵁ F.U)
  obtain ⟨e⟩ := F.compareLevel B S s
  have := etale S s good
  exact Algebra.Etale.of_equiv e.symm

end FiniteMapData

end AlgebraicGeometry.SmoothProperCurve
