/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Kummer.OpenKummerGenericRootFiber
public import Nyll.AnabelianGeometry.FiniteField.Kummer.NativeKummerFirstQuotient
public import Nyll.EtaleFundamentalGroups.Cohomology.TorsorFirstQuotient
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AffineFieldSource

/-!
# Original open Kummer covers and the first arithmetic quotient

At degree `|kˣ|`, the original normalized Kummer cover is a torsor under
scalars from the original finite field. Its deck transformations commute
with full arithmetic monodromy. The first quotient therefore retains the
action on each root of the specified generic function, even for a
disconnected cover and for functions having boundary zeros and poles.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale AlgebraicCurve.CurveModel.OpenKummer
open EtaleFundamentalGroups.Cohomology ProCGroups.Abelian
open JacobianVarieties.Kummer TopologicalSpace
open scoped CategoryTheory.PreGaloisCategory FintypeCatDiscrete

namespace AnabelianGeometry.FiniteField.NativeKummer

variable (k F : Type u) [Field k] [Finite k] [Field F] [Algebra k F]
  (M : AlgebraicCurve.CurveModel k F) (S : Set (AlgebraicCurve.Place k F))
  (w : AlgebraicCurve.Pic0.openKummerUnits k F S (finiteDegree k))
  {X : Scheme.{u}} [IsIntegral X] [CompactSpace X]
  (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
  (hi : ∀ (y : X) (x : closedPoints M.C), x.val = j y → M.placeOfPoint x ∉ S)
  (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra X.functionField Ω]
  [IsSepClosure X.functionField Ω]

local notation "n" => finiteDegree k
local notation "hn" => finiteDegree_isUnit k k
local notation "xi" => ξ X.functionField Ω ≫ X.fromSpecStalk (genericPoint X)
local notation "W" => M.openKummerCover S n hn w j hj hi
local notation "P" => ObjectProperty.FullSubcategory.obj
  (CategoryTheory.Functor.obj (FiniteEtale.fiber xi) W : FintypeCat)

/-- The specified Kummer function, as a unit in the actual function
field of the original open curve. -/
def openKummerFunctionUnit : X.functionFieldˣ :=
  Units.map ((j.denseFieldMap hj).toMonoidHom.comp M.ffEquiv.toMonoidHom) w.val

omit [CompactSpace X] [IsOpenImmersion j] in
/-- The retained generic unit is the original function through the
actual open-immersion map. -/
theorem openKummerFunctionUnit_val :
    (openKummerFunctionUnit k F M S w j hj : X.functionField) =
      j.denseFieldMap hj (M.ffEquiv (w.val : F)) := rfl

/-- Full arithmetic monodromy on the actual normalized open Kummer
cover factors through the original first quotient. -/
theorem openKummer_smul_eq_of_arithmeticFirstMk_eq
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (π : π₁ᵉᵗ(xi) →ₜ* Γ) (g h : π₁ᵉᵗ(xi))
    (heq : arithmeticFirstMk π.toMonoidHom.ker g =
      arithmeticFirstMk π.toMonoidHom.ker h) (z : P) : g • z = h • z := by
  let aroot : MulAction (rootsOfUnity (n : ℕ) k) P :=
    kummerGeometricRootAction M S n w j hj hi hn xi
  obtain ⟨e, hscale, _hfield⟩ :=
    exists_arithmeticKummerFiber_genericRootEquiv M S n w j hj hi hn (Ω := Ω)
  let a : MulAction kˣ P := MulAction.compHom P (finiteScalarRoot k k)
  have hscale' (u : kˣ) (x : P) :
      (e (u • x)).val = pointScalar (j ≫ M.toBase) xi (u : k) * (e x).val := by
    change (e ((finiteScalarRoot k k u) • x)).val = _
    exact hscale (finiteScalarRoot k k u) x
  have hg : algebraMap X.functionField Ω
      (j.denseFieldMap hj (M.ffEquiv (w.val : F))) ≠ 0 := by
    intro hzero
    apply Units.ne_zero w.val
    apply M.ffEquiv.injective
    apply (j.denseFieldMap hj).injective
    apply (algebraMap X.functionField Ω).injective
    simpa only [map_zero] using hzero
  have hnonzero (x : P) : (e x).val ≠ 0 := by
    intro hzero
    apply hg
    exact (e x).property.symm.trans
      ((congrArg (fun t : Ω => t ^ Nat.card kˣ) hzero).trans
        (zero_pow (Nat.card_pos (α := kˣ)).ne'))
  have hexists (x y : P) : ∃! u : kˣ, u • x = y := by
    obtain ⟨u, hu, huniq⟩ := finiteField_rootScale k
      (pointScalar (j ≫ M.toBase) xi) (e x).val (e y).val (hnonzero x)
      ((e x).property.trans (e y).property.symm)
    refine ⟨u, e.injective (Subtype.ext ((hscale' u x).trans hu)), ?_⟩
    intro v hv
    exact huniq v ((hscale' v x).symm.trans (congrArg (fun t : P => (e t).val) hv))
  let d (x y : P) : kˣ := (hexists y x).exists.choose
  have hd (x y : P) : d x y • y = x := (hexists y x).exists.choose_spec
  let torsor : Torsor kˣ P :=
    { toMulAction := a
      sdiv := d
      nonempty := kummerGeometricFiber_nonempty M S n w j hj hi hn xi
      sdiv_smul' := hd
      smul_sdiv' := fun u x => (hexists x (u • x)).unique (hd (u • x) x) rfl }
  have rootComm : SMulCommClass π₁ᵉᵗ(xi) (rootsOfUnity (n : ℕ) k) P :=
    kummerGeometricRootAction_commutes M S n w j hj hi hn xi
  have : SMulCommClass π₁ᵉᵗ(xi) kˣ P := ⟨fun γ u x =>
    rootComm.smul_comm γ (finiteScalarRoot k k u) x⟩
  let : TopologicalSpace kˣ := ⊥
  have : DiscreteTopology kˣ := ⟨rfl⟩
  exact torsor_smul_eq_of_arithmeticFirstMk_eq (A := kˣ) π g h heq z

include hi in
/-- Matching original first-quotient elements have the same action on
every root of the original open Kummer function in the supplied closure. -/
theorem openKummer_root_eq_of_fieldSource_firstMk_eq
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (π : π₁ᵉᵗ(xi) →ₜ* Γ) (σ τ : Gal(Ω/X.functionField))
    (heq : arithmeticFirstMk π.toMonoidHom.ker
        (fieldSourceAbsoluteGaloisHom X.functionField Ω
          (X.fromSpecStalk (genericPoint X)) σ) =
      arithmeticFirstMk π.toMonoidHom.ker
        (fieldSourceAbsoluteGaloisHom X.functionField Ω
          (X.fromSpecStalk (genericPoint X)) τ))
    (r : Ω) (hr : r ^ Nat.card kˣ = algebraMap X.functionField Ω
      (j.denseFieldMap hj (M.ffEquiv (w.val : F)))) : σ r = τ r := by
  let aroot : MulAction (rootsOfUnity (n : ℕ) k) P :=
    kummerGeometricRootAction M S n w j hj hi hn xi
  obtain ⟨e, _hscale, hfield⟩ :=
    exists_arithmeticKummerFiber_genericRootEquiv M S n w j hj hi hn (Ω := Ω)
  let z : P := e.symm ⟨r, hr⟩
  have hz : (e z).val = r := congrArg Subtype.val (e.apply_symm_apply ⟨r, hr⟩)
  have h := congrArg (fun x : P => (e x).val)
    (openKummer_smul_eq_of_arithmeticFirstMk_eq k F M S w j hj hi Ω π
      (fieldSourceAbsoluteGaloisHom X.functionField Ω
        (X.fromSpecStalk (genericPoint X)) σ)
      (fieldSourceAbsoluteGaloisHom X.functionField Ω
        (X.fromSpecStalk (genericPoint X)) τ) heq z)
  rw [fieldSourceAbsoluteGaloisHom_apply_toAut,
    fieldSourceAbsoluteGaloisHom_apply_toAut, hfield σ z, hfield τ z, hz] at h
  exact h

end AnabelianGeometry.FiniteField.NativeKummer
