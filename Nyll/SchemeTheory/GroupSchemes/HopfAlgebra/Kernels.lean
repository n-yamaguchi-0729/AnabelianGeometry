/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.Flat.Basic
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.InducedStructure
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.SaturatedLattice

/-! # Coinvariants as the equalizer of the two canonical tensor embeddings -/

@[expose] public section

namespace HopfAlgebra

open scoped TensorProduct

universe u v w

variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Bialgebra R A]
    {B : Type w} [CommRing B] [Bialgebra R B] (π : A →ₐc[R] B)

/-- Coaction obtained from the coproduct and the quotient map. -/
noncomputable def coaction : A →ₐ[R] A ⊗[R] B :=
  (Algebra.TensorProduct.map (.id R A) π.toAlgHom).comp (Bialgebra.comulAlgHom R A)

/-- The canonical algebra map for the coaction. -/
noncomputable def canAlgHom : A ⊗[R] A →ₐ[R] A ⊗[R] B :=
  Algebra.TensorProduct.productMap Algebra.TensorProduct.includeLeft (coaction π)

/-- The underlying linear map of the canonical algebra map. -/
noncomputable def canMap : A ⊗[R] A →ₗ[R] A ⊗[R] B := (canAlgHom π).toLinearMap

@[simp] theorem canAlgHom_tmul (a b : A) :
    canAlgHom π (a ⊗ₜ[R] b) = (a ⊗ₜ[R] (1 : B)) * coaction π b := rfl

@[simp] theorem canMap_tmul (a b : A) :
    canMap π (a ⊗ₜ[R] b) = (a ⊗ₜ[R] (1 : B)) * coaction π b := rfl

theorem canMap_tmul_one (a : A) : canMap π (a ⊗ₜ[R] 1) = a ⊗ₜ[R] 1 :=
  Algebra.TensorProduct.productMap_left_apply (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B)
    (coaction π) a

theorem canMap_one_tmul (a : A) : canMap π (1 ⊗ₜ[R] a) = coaction π a :=
  Algebra.TensorProduct.productMap_right_apply
    (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B)
    (coaction π) a

/-- The subalgebra of coinvariants. -/
noncomputable def hopfKer : Subalgebra R A :=
  AlgHom.equalizer ((canAlgHom π).comp Algebra.TensorProduct.includeRight)
    ((canAlgHom π).comp Algebra.TensorProduct.includeLeft)

theorem mem_hopfKer_iff (a : A) :
    a ∈ hopfKer π ↔ coaction π a = a ⊗ₜ[R] 1 := by
  change canMap π (1 ⊗ₜ[R] a) = canMap π (a ⊗ₜ[R] 1) ↔ _
  rw [canMap_tmul_one, canMap_one_tmul]

theorem coaction_eq_of_mem {a : A} (h : a ∈ hopfKer π) :
    coaction π a = a ⊗ₜ[R] 1 := (mem_hopfKer_iff π a).mp h

theorem canMap_mul_tmul (a a' : A) {h : A} (hh : h ∈ hopfKer π) :
    canMap π ((a * h) ⊗ₜ[R] a') = canMap π (a ⊗ₜ[R] (h * a')) := by
  have e : canAlgHom π (1 ⊗ₜ[R] h) = canAlgHom π (h ⊗ₜ[R] 1) := hh
  have swap := congrArg (fun z => canAlgHom π (a ⊗ₜ[R] a') * z) e.symm
  simp only [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one] at swap
  rw [mul_comm h a']
  exact swap

/-- Relations imposing balance over the coinvariants. -/
def balancingRelations : Set (A ⊗[R] A) :=
  Set.range fun t : A × ↥(hopfKer π) × A =>
    (t.1 * t.2.1.val) ⊗ₜ[R] t.2.2 - t.1 ⊗ₜ[R] (t.2.1.val * t.2.2)

theorem balancing_le_ker : Submodule.span R (balancingRelations π) ≤ LinearMap.ker (canMap π) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x, h, y⟩, rfl⟩
  exact LinearMap.mem_ker.mpr ((map_sub (canMap π) _ _).trans
    (sub_eq_zero.mpr (canMap_mul_tmul π x y h.property)))

theorem canMap_eq_zero_of_mem_span {z : A ⊗[R] A}
    (hz : z ∈ Submodule.span R (balancingRelations π)) : canMap π z = 0 :=
  LinearMap.mem_ker.mp (balancing_le_ker π hz)

/-- Exactness after imposing the balancing relations, with all targets attained. -/
def IsHopfGalois : Prop :=
  Function.Surjective (canMap π) ∧ LinearMap.ker (canMap π) =
    Submodule.span R (balancingRelations π)

theorem isHopfGalois_iff : IsHopfGalois π ↔ Function.Surjective (canMap π) ∧
    ∀ z, canMap π z = 0 → z ∈ Submodule.span R (balancingRelations π) := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro e z hz
    rw [← e]
    exact LinearMap.mem_ker.mpr hz
  exact fun h => le_antisymm (fun z hz => h z (LinearMap.mem_ker.mp hz)) (balancing_le_ker π)

end HopfAlgebra

/-!
## The Hopf structure on coinvariants

Use postcomposition and precomposition on convolution algebras to compute inverses.
When the coproduct is symmetric, coassociativity puts the coproduct of a coinvariant
in both tensor kernels. The shared flat subalgebra construction then applies.
-/

namespace HopfAlgebra.HopfKerHopf

open Coalgebra WithConv
open scoped TensorProduct

universe u v w

section
variable {R : Type u} [CommSemiring R] {A : Type v} [Semiring A] [HopfAlgebra R A]

private theorem post_cancel {C : Type*} [Semiring C] [Algebra R C] (i : A →ₐ[R] C) :
    toConv (i.toLinearMap ∘ₗ antipode R) * toConv i.toLinearMap = 1 := by
  let F := AlgHom.convPostcomp (C := A) i
  exact (map_mul F (toConv (antipode R)) (toConv LinearMap.id)).symm.trans
    ((congrArg F LinearMap.antipode_mul_id).trans (map_one F))

theorem comul_antipode (a : A) :
    comul (antipode R a) =
      TensorProduct.comm R A A (TensorProduct.map (antipode R) (antipode R) (comul a)) := by
  let l : A →ₐ[R] A ⊗[R] A := Algebra.TensorProduct.includeLeft
  let r : A →ₐ[R] A ⊗[R] A := Algebra.TensorProduct.includeRight
  let L := toConv (l.toLinearMap ∘ₗ antipode R)
  let P := toConv (r.toLinearMap ∘ₗ antipode R)
  let Δ := toConv (comul : A →ₗ[R] A ⊗[R] A)
  have split : Δ = toConv l.toLinearMap * toConv r.toLinearMap := by
    apply WithConv.ext
    apply LinearMap.ext
    intro z
    have pair : LinearMap.mul' R (A ⊗[R] A) ∘ₗ TensorProduct.map l.toLinearMap r.toLinearMap =
        LinearMap.id := by
      apply TensorProduct.ext'
      intro x y
      change (x ⊗ₜ[R] (1 : A)) * ((1 : A) ⊗ₜ[R] y) = x ⊗ₜ[R] y
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    exact (LinearMap.congr_fun pair (comul z)).symm
  have inv : P * L * Δ = 1 := by
    rw [split, mul_assoc, ← mul_assoc L, show L * toConv l.toLinearMap = 1 from post_cancel l,
      one_mul]
    exact post_cancel r
  have agree : P * L = toConv ((comul : A →ₗ[R] A ⊗[R] A) ∘ₗ antipode R) :=
    left_inv_eq_right_inv inv LinearMap.comul_right_inv
  have swap : LinearMap.mul' R (A ⊗[R] A) ∘ₗ TensorProduct.map P.ofConv L.ofConv =
      (TensorProduct.comm R A A).toLinearMap ∘ₗ TensorProduct.map (antipode R) (antipode R) := by
    apply TensorProduct.ext'
    intro x y
    change ((1 : A) ⊗ₜ[R] antipode R x) * (antipode R y ⊗ₜ[R] (1 : A)) =
      antipode R y ⊗ₜ[R] antipode R x
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  exact (LinearMap.congr_fun (congrArg WithConv.ofConv agree.symm) a).trans
    (LinearMap.congr_fun swap (comul a))

end

variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [HopfAlgebra R A]
variable {B : Type w} [CommRing B] [HopfAlgebra R B] (π : A →ₐc[R] B)

theorem map_antipode (a : A) : π (antipode R a) = antipode R (π a) := by
  let F := CoalgHom.convPrecomp (A := B) π.toCoalgHom
  have inv : toConv π.toLinearMap * toConv (antipode R ∘ₗ π.toLinearMap) = 1 :=
    (map_mul F (toConv LinearMap.id) (toConv (antipode R))).symm.trans
      ((congrArg F LinearMap.id_mul_antipode).trans (map_one F))
  exact LinearMap.congr_fun (toConv_injective (left_inv_eq_right_inv
    (post_cancel π.toAlgHom) inv)) a

theorem antipode_mem [Coalgebra.IsCocomm R A] {a : A} (ha : a ∈ hopfKer π) :
    antipode R a ∈ hopfKer π := by
  let p := π.toLinearMap
  let q := TensorProduct.map (LinearMap.id : A →ₗ[R] A) p
  have eq : q (comul a) = a ⊗ₜ[R] (1 : B) := coaction_eq_of_mem π ha
  have compat : q ∘ₗ (TensorProduct.comm R A A).toLinearMap ∘ₗ
      TensorProduct.map (antipode R) (antipode R) =
      TensorProduct.map (antipode R) (antipode R) ∘ₗ q ∘ₗ
        (TensorProduct.comm R A A).toLinearMap := by
    apply TensorProduct.ext'
    intro x y
    exact congrArg (fun b => antipode R y ⊗ₜ[R] b) (map_antipode π x)
  rw [mem_hopfKer_iff]
  change q (comul (antipode R a)) = antipode R a ⊗ₜ[R] (1 : B)
  rw [comul_antipode]
  refine (LinearMap.congr_fun compat (comul a)).trans ?_
  change TensorProduct.map (antipode R) (antipode R)
    (q (TensorProduct.comm R A A (comul a))) = _
  rw [comm_comul, eq, TensorProduct.map_tmul, antipode_one]

private theorem invariant_right {a : A} (ha : a ∈ hopfKer π) :
    ((coaction π).toLinearMap -
      (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B).toLinearMap).lTensor A
      (comul a) = 0 := by
  let Δ := (comul : A →ₗ[R] A ⊗[R] A)
  let q := π.toLinearMap.lTensor A
  let e := TensorProduct.assoc R A A B
  let i := (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B).toLinearMap
  have inter : q.lTensor A ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A =
      e.toLinearMap ∘ₗ Δ.rTensor B ∘ₗ q := by
    apply TensorProduct.ext'
    intro x y
    change q.lTensor A (TensorProduct.assoc R A A A (Δ x ⊗ₜ[R] y)) =
      e (Δ x ⊗ₜ[R] π y)
    generalize Δ x = z
    induction z using TensorProduct.inductionOn with
    | tmul b c => rfl
    | add v w hv hw =>
      simp only [TensorProduct.add_tmul, map_add, hv, hw]
  have unit (z : A ⊗[R] A) : e (z ⊗ₜ[R] (1 : B)) = i.lTensor A z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add v w hv hw => rw [TensorProduct.add_tmul, map_add, map_add, hv, hw]
  rw [LinearMap.lTensor_sub, LinearMap.sub_apply, sub_eq_zero]
  change (q ∘ₗ Δ).lTensor A (Δ a) = i.lTensor A (Δ a)
  rw [LinearMap.lTensor_comp, LinearMap.comp_apply]
  unfold Δ
  rw [← Coalgebra.coassoc_apply]
  refine (LinearMap.congr_fun inter (Δ a)).trans ?_
  change e (Δ.rTensor B (q (Δ a))) = _
  rw [show q (Δ a) = a ⊗ₜ[R] (1 : B) from coaction_eq_of_mem π ha, LinearMap.rTensor_tmul, unit]

open SchemeTheory.HopfSubalgebras
open SchemeTheory.HopfSubalgebras.ReducedCase.InducedStructure

variable [Module.Flat R A] [Module.Flat R B] [Module.Flat R ↥(hopfKer π)]
variable [Coalgebra.IsCocomm R A]

/-- The comultiplication restricts to the Hopf kernel. -/
theorem comul_closed (a : A) (ha : a ∈ hopfKer π) :
    comul (R := R) a ∈ Submodule.span R
      {t : A ⊗[R] A | ∃ x ∈ hopfKer π, ∃ y ∈ hopfKer π, t = x ⊗ₜ[R] y} := by
  let K := (hopfKer π).toSubmodule
  let d := (coaction π).toLinearMap -
    (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B).toLinearMap
  have ex : Function.Exact K.subtype d := by
    intro x
    change coaction π x - x ⊗ₜ[R] (1 : B) = 0 ↔ x ∈ Set.range K.subtype
    exact sub_eq_zero.trans ((mem_hopfKer_iff π x).symm.trans
      ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.property⟩)
  have right : d.lTensor A (comul a) = 0 := invariant_right π ha
  have left : d.rTensor A (comul a) = 0 := by
    change TensorProduct.map d LinearMap.id (comul a) = 0
    rw [← comm_comul (R := R) a, TensorProduct.map_comm]
    exact (congrArg (TensorProduct.comm R A (A ⊗[R] B)) right).trans (map_zero _)
  apply (FiniteGeneration.tensorRange_iff (hopfKer π) _).mp
  exact SchemeTheory.SaturatedLattice.tensor_mem_range_of_exact K d ex left right

noncomputable instance instHopfAlgebra : HopfAlgebra R ↥(hopfKer π) :=
  hopfAlgebra (hopfKer π) (comul_closed π) (fun _ => antipode_mem π)

/-- The linear inclusion of the Hopf kernel. -/
noncomputable abbrev valL : ↥(hopfKer π) →ₗ[R] A := (hopfKer π).val.toLinearMap

theorem map_val_val_comul (s : ↥(hopfKer π)) :
    TensorProduct.map (valL π) (valL π) (comul (R := R) s) = comul (R := R) (s : A) :=
  square (hopfKer π) (comul_closed π) s

theorem counit_coe (s : ↥(hopfKer π)) :
    counit (R := R) s = counit (R := R) (s : A) := rfl

@[simp] theorem coe_antipode (s : ↥(hopfKer π)) :
    ((antipode R s : ↥(hopfKer π)) : A) = antipode R (s : A) := rfl

instance instIsCocomm : Coalgebra.IsCocomm R ↥(hopfKer π) where
  comm_comp_comul := by
    apply LinearMap.ext
    intro x
    apply TensorProduct.map_injective_of_flat_flat (valL π) (valL π)
      Subtype.val_injective Subtype.val_injective
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_comm,
      map_val_val_comul, comm_comul]

/-- The coalgebra map from the Hopf kernel. -/
noncomputable def hopfKerVal : ↥(hopfKer π) →ₐc[R] A :=
  { (hopfKer π).val with
    map_smul' := fun r x => map_smul (valL π) r x
    counit_comp := rfl
    map_comp_comul := LinearMap.ext (map_val_val_comul π) }

@[simp] theorem hopfKerVal_apply (s : ↥(hopfKer π)) : hopfKerVal π s = (s : A) := rfl

theorem hopfKerVal_injective : Function.Injective (hopfKerVal π) := Subtype.val_injective

end HopfAlgebra.HopfKerHopf

namespace HopfAlgebra

export HopfKerHopf
  (hopfKerVal hopfKerVal_apply hopfKerVal_injective map_val_val_comul counit_coe coe_antipode
  antipode_mem map_antipode comul_antipode)

end HopfAlgebra
