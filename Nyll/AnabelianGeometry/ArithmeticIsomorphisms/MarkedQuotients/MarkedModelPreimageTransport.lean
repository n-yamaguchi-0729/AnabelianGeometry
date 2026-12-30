module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MarkedModelOuterComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization

/-!
# Marked maps through the same finite model comparisons

Once each finite model is identified with an actual retained preimage, the
same comparisons transport every original marked representative. The exact
square on model elements applies in particular to the given comparison and
to the marked map of a reconstructed scheme isomorphism.
-/

@[expose] public section

open ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- The comparison of a finite model with the indicated original preimage,
including the literal change of arithmetic label. -/
structure MarkedModelPreimage
    {P A Γ Δ : Type*} [Group P] [TopologicalSpace P] [Group A] [TopologicalSpace A]
    [Group Γ] [TopologicalSpace Γ] [Group Δ]
    (p : P →ₜ* Γ) (a : A →* Δ) (H : Subgroup Γ) (i : Δ →* Γ) where
  /-- The model group's equivalence with the original retained preimage. -/
  equiv : A ≃ₜ* H.comap p.toMonoidHom
  /-- The model arithmetic label followed by the same coefficient inclusion. -/
  label : ∀ x, p (equiv x).val = i (a x)

section Kernel

variable {P A Γ Δ : Type*} [Group P] [TopologicalSpace P] [Group A] [TopologicalSpace A]
    [Group Γ] [TopologicalSpace Γ] [Group Δ]
    (p : P →ₜ* Γ) (a : A →* Δ) (H : Subgroup Γ) (i : Δ →* Γ) (hi : Function.Injective i)
    (S : MarkedModelPreimage p a H i)

/-- The same model comparison gives the literal equivalence of geometric
kernels. An original geometric element is in every arithmetic preimage. -/
def MarkedModelPreimage.geometricKernelEquiv : a.ker ≃ₜ* p.toMonoidHom.ker := by
  have hf (x : a.ker) : p (S.equiv x.val).val = 1 :=
    (S.label x.val).trans ((congrArg i x.property).trans i.map_one)
  let j (y : p.toMonoidHom.ker) : H.comap p.toMonoidHom := ⟨y.val, by
    change p y.val ∈ H
    rw [show p y.val = 1 from y.property]
    exact H.one_mem⟩
  have hg (y : p.toMonoidHom.ker) : a (S.equiv.symm (j y)) = 1 := by
    apply hi
    calc
      i (a (S.equiv.symm (j y))) = p (S.equiv (S.equiv.symm (j y))).val :=
        (S.label _).symm
      _ = p y.val := congrArg (fun z => p z.val) (S.equiv.apply_symm_apply (j y))
      _ = i 1 := y.property.trans i.map_one.symm
  exact
    { toMulEquiv :=
        { toFun := fun x => ⟨(S.equiv x.val).val, hf x⟩
          invFun := fun y => ⟨S.equiv.symm (j y), hg y⟩
          left_inv := fun x => Subtype.ext (S.equiv.symm_apply_apply x.val)
          right_inv := fun y => Subtype.ext
            (congrArg (fun z : H.comap p.toMonoidHom => z.val) (S.equiv.apply_symm_apply (j y)))
          map_mul' := fun x y => Subtype.ext
            (congrArg (fun z : H.comap p.toMonoidHom => z.val) (S.equiv.map_mul x.val y.val)) }
      continuous_toFun := (continuous_subtypeVal.comp
        (S.equiv.continuous_toFun.comp continuous_subtypeVal)).subtype_mk _
      continuous_invFun := (S.equiv.continuous_invFun.comp
        (continuous_subtypeVal.subtype_mk _)).subtype_mk _ }

/-- The kernel equivalence uses the original preimage comparison on elements. -/
theorem MarkedModelPreimage.geometricKernelEquiv_val (x : a.ker) :
    (S.geometricKernelEquiv p a H i hi x).val = (S.equiv x.val).val := rfl

end Kernel

section

variable {P Q A B Γ Δ : Type*}
    [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]
    [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
    [Group Γ] [TopologicalSpace Γ] [Group Δ]
    (p : P →ₜ* Γ) (q : Q →ₜ* Γ) (H : Subgroup Γ)
    (a : A →* Δ) (b : B →* Δ) (i : Δ →* Γ) (hi : Function.Injective i)
    (S : MarkedModelPreimage p a H i) (T : MarkedModelPreimage q b H i)

/-- Transport the specified original marked map through the given two model
comparisons. These comparisons do not depend on the marked map. -/
def OverQuotientEquiv.transportThroughMarkedModels
    (e : OverQuotientEquiv p.toMonoidHom q.toMonoidHom) : OverQuotientEquiv a b := by
  let eH := markedArithmeticPreimageEquiv e.val p.toMonoidHom q.toMonoidHom e.property H
  let eL := S.equiv.trans (eH.trans T.equiv.symm)
  refine ⟨eL, ?_⟩
  intro x
  have h (x : A) : (T.equiv (eL x)).val = e.val (S.equiv x).val :=
    congrArg Subtype.val (T.equiv.apply_symm_apply (eH (S.equiv x)))
  apply hi
  exact (T.label (eL x)).symm.trans
    ((congrArg q (h x)).trans ((e.property (S.equiv x).val).trans (S.label x)))

/-- Evaluation of the transported map on the same element of the original
retained preimage. It holds for any original marked representative. -/
theorem OverQuotientEquiv.transportThroughMarkedModels_square
    (e : OverQuotientEquiv p.toMonoidHom q.toMonoidHom) (x : A) :
    (T.equiv ((OverQuotientEquiv.transportThroughMarkedModels p q H a b i hi S T e).val x)).val =
      e.val (S.equiv x).val :=
  congrArg Subtype.val (T.equiv.apply_symm_apply
    (markedArithmeticPreimageEquiv e.val p.toMonoidHom q.toMonoidHom e.property H (S.equiv x)))

/-- Model representatives match exactly when the corresponding original
retained elements match. -/
theorem OverQuotientEquiv.transportThroughMarkedModels_apply_eq_iff
    (e : OverQuotientEquiv p.toMonoidHom q.toMonoidHom) (x : A) (y : B) :
    (OverQuotientEquiv.transportThroughMarkedModels p q H a b i hi S T e).val x = y ↔
      e.val (S.equiv x).val = (T.equiv y).val := by
  have h := OverQuotientEquiv.transportThroughMarkedModels_square p q H a b i hi S T e x
  exact ⟨fun hxy => h.symm.trans (congrArg (fun v => (T.equiv v).val) hxy),
    fun hxy => T.equiv.injective (Subtype.ext (h.trans hxy))⟩

/-- The same square holds on the geometric kernels of both the model and
original marked maps. -/
theorem OverQuotientEquiv.transportThroughMarkedModels_geometricKernel_square
    (e : OverQuotientEquiv p.toMonoidHom q.toMonoidHom) (x : a.ker) :
    let eL := OverQuotientEquiv.transportThroughMarkedModels p q H a b i hi S T e
    T.geometricKernelEquiv q b H i hi
        (kernelContinuousMulEquiv eL.val a b eL.property x) =
      kernelContinuousMulEquiv e.val p.toMonoidHom q.toMonoidHom e.property
        (S.geometricKernelEquiv p a H i hi x) := by
  intro eL
  exact Subtype.ext
    (OverQuotientEquiv.transportThroughMarkedModels_square p q H a b i hi S T e x.val)

/-- Agreement on the original geometric abelianization remains agreement on
the geometric abelianization of the same finite model maps. -/
theorem transportThroughMarkedModels_abelianKernel_eq
    [IsTopologicalGroup P] [IsTopologicalGroup Q] [IsTopologicalGroup A] [IsTopologicalGroup B]
    (e f : OverQuotientEquiv p.toMonoidHom q.toMonoidHom) :
    let eK := kernelContinuousMulEquiv e.val p.toMonoidHom q.toMonoidHom e.property
    let fK := kernelContinuousMulEquiv f.val p.toMonoidHom q.toMonoidHom f.property
    let eL := OverQuotientEquiv.transportThroughMarkedModels p q H a b i hi S T e
    let fL := OverQuotientEquiv.transportThroughMarkedModels p q H a b i hi S T f
    let eLK := kernelContinuousMulEquiv eL.val a b eL.property
    let fLK := kernelContinuousMulEquiv fL.val a b fL.property
    (∀ x, TopologicalAbelianization.mk q.toMonoidHom.ker (eK x) =
      TopologicalAbelianization.mk q.toMonoidHom.ker (fK x)) →
    ∀ x, TopologicalAbelianization.mk b.ker (eLK x) =
      TopologicalAbelianization.mk b.ker (fLK x) := by
  intro eK fK eL fL eLK fLK h x
  let t := T.geometricKernelEquiv q b H i hi
  have he : t (eLK x) = eK (S.geometricKernelEquiv p a H i hi x) :=
    OverQuotientEquiv.transportThroughMarkedModels_geometricKernel_square p q H a b i hi S T e x
  have hf : t (fLK x) = fK (S.geometricKernelEquiv p a H i hi x) :=
    OverQuotientEquiv.transportThroughMarkedModels_geometricKernel_square p q H a b i hi S T f x
  apply (TopologicalAbelianization.congr t).injective
  rw [TopologicalAbelianization.congr_apply_mk, TopologicalAbelianization.congr_apply_mk, he, hf]
  exact h (S.geometricKernelEquiv p a H i hi x)

/-- A geometric inner comparison of two maps in the same finite model
comparisons gives a geometric inner comparison of their original maps. -/
theorem geometricInnerRelated_of_transportThroughMarkedModels [IsTopologicalGroup Q]
    (e f : OverQuotientEquiv p.toMonoidHom q.toMonoidHom)
    (hc : Subgroup.center q.toMonoidHom.ker = ⊥)
    (h : GeometricInnerRelated
      (OverQuotientEquiv.transportThroughMarkedModels p q H a b i hi S T e)
      (OverQuotientEquiv.transportThroughMarkedModels p q H a b i hi S T f)) :
    GeometricInnerRelated e f :=
  geometricInnerRelated_of_finiteModel_comparison p q H a b i S.equiv T.equiv T.label e f
    (OverQuotientEquiv.transportThroughMarkedModels p q H a b i hi S T e)
    (OverQuotientEquiv.transportThroughMarkedModels p q H a b i hi S T f)
    (OverQuotientEquiv.transportThroughMarkedModels_square p q H a b i hi S T e)
    (OverQuotientEquiv.transportThroughMarkedModels_square p q H a b i hi S T f)
    hc h

/-- The same model transport also sends original geometric inner equivalence
to geometric inner equivalence of the model maps. -/
theorem GeometricInnerRelated.transportThroughMarkedModels
    {e f : OverQuotientEquiv p.toMonoidHom q.toMonoidHom}
    (h : GeometricInnerRelated e f) :
    GeometricInnerRelated
      (OverQuotientEquiv.transportThroughMarkedModels p q H a b i hi S T e)
      (OverQuotientEquiv.transportThroughMarkedModels p q H a b i hi S T f) := by
  obtain ⟨c, hc, hconj⟩ := h
  let u := T.geometricKernelEquiv q b H i hi
  let d : b.ker := u.symm ⟨c, hc⟩
  have hd : (T.equiv d.val).val = c :=
    congrArg Subtype.val (u.apply_symm_apply ⟨c, hc⟩)
  refine ⟨d.val, d.property, ?_⟩
  intro x
  apply T.equiv.injective
  apply Subtype.ext
  let eL := OverQuotientEquiv.transportThroughMarkedModels p q H a b i hi S T e
  let fL := OverQuotientEquiv.transportThroughMarkedModels p q H a b i hi S T f
  change (T.equiv (fL.val x)).val = (T.equiv (d.val * eL.val x * d.val⁻¹)).val
  rw [map_mul, map_mul, map_inv]
  change (T.equiv (fL.val x)).val =
    (T.equiv d.val).val * (T.equiv (eL.val x)).val * (T.equiv d.val).val⁻¹
  exact (OverQuotientEquiv.transportThroughMarkedModels_square p q H a b i hi S T f x).trans
    ((hconj (S.equiv x).val).trans (by
      rw [hd, OverQuotientEquiv.transportThroughMarkedModels_square]))

end

end AnabelianGeometry.ArithmeticIsomorphisms
