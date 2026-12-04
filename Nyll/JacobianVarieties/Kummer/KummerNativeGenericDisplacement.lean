/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerLocalDeckScaling
public import Nyll.JacobianVarieties.Kummer.OpenCurveCoverGenericCharacter
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldMonodromyLift
public import Nyll.AlgebraicCurves.Models.Ramification.OpenBoundary

/-! # The named Kummer character is the displacement on a native root chart -/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry AlgebraicCurve CategoryTheory CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Kummer JacobianVarieties.Kummer
open scoped FintypeCatDiscrete

namespace EtaleFundamentalGroups.Kummer

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
variable (n : ℕ) (a : k) (β : Ω) (hβ : β ^ n = algebraMap k Ω a)

/-- Evaluate the equation of an affine Kummer root at the specified root. -/
def affineKummerRootLift :
    AdjoinRoot (Polynomial.X ^ n - Polynomial.C a) →ₐ[k] Ω :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId k Ω) β (by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    exact sub_eq_zero.mpr hβ)

private theorem affineKummerRootLift_root :
    affineKummerRootLift n a β hβ (AdjoinRoot.root _) = β :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The point of the actual root algebra with the specified root coordinate. -/
def affineKummerRootPoint :
    Spec (.of Ω) ⟶ Spec (.of (AdjoinRoot (Polynomial.X ^ n - Polynomial.C a))) :=
  Spec.map (CommRingCat.ofHom (affineKummerRootLift n a β hβ).toRingHom)

theorem affineKummerRootPoint_over :
    affineKummerRootPoint n a β hβ ≫ kummerAffineRootProjection n a =
      Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by
  let l := affineKummerRootLift n a β hβ
  let i := algebraMap k (AdjoinRoot (Polynomial.X ^ n - Polynomial.C a))
  change Spec.map (CommRingCat.ofHom l.toRingHom) ≫ Spec.map (CommRingCat.ofHom i) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : l.toRingHom.comp i = algebraMap k Ω := RingHom.ext l.commutes
  exact congrArg (fun t : k →+* Ω => Spec.map (CommRingCat.ofHom t)) h

theorem affineKummerRootPoint_scale_eq_fieldAut
    (σ : Ω ≃ₐ[k] Ω) (ζ : rootsOfUnity n k)
    (hζ : algebraMap k Ω ((ζ : kˣ) : k) * β = σ β) :
    affineKummerRootPoint n a β hβ ≫ kummerAffineScaleMap n a ζ =
      Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ affineKummerRootPoint n a β hβ := by
  let l := affineKummerRootLift n a β hβ
  have h : l.comp (kummerRootScale n a ζ) = σ.toAlgHom.comp l := by
    apply AdjoinRoot.algHom_ext
    change l (kummerRootScale n a ζ (AdjoinRoot.root _)) = σ (l (AdjoinRoot.root _))
    rw [kummerRootScale_root, map_mul, AlgHom.commutes,
      show l (AdjoinRoot.root (Polynomial.X ^ n - Polynomial.C a)) = β from
        affineKummerRootLift_root n a β hβ]
    exact hζ
  change Spec.map (CommRingCat.ofHom l.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (kummerRootScale n a ζ).toRingHom) =
    Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ Spec.map (CommRingCat.ofHom l.toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun t : AdjoinRoot (Polynomial.X ^ n - Polynomial.C a) →ₐ[k] Ω =>
    Spec.map (CommRingCat.ofHom t.toRingHom)) h

end EtaleFundamentalGroups.Kummer

namespace AlgebraicCurve.CurveModel.OpenKummer

variable {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
variable (M : CurveModel K F) (n : ℕ+)
variable {X : Scheme.{u}} [IsIntegral X] [CompactSpace X]
variable (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
variable (hn : IsUnit ((n : ℕ) : K))
variable (w : Pic0.openKummerUnits K F (M.openBoundaryPlaces j) n)
variable {Ω : Type u} [Field Ω] [Algebra X.functionField Ω]
variable [IsSepClosure X.functionField Ω]

/-- At the original geometric generic fibre, the named rational Kummer
character gives the actual fibre displacement in any chart built with this
same equation and the native root scalings. -/
theorem exists_nativeRootPoint_with_namedKummerDisplacement
    (W : FiniteEtale X) (sc : rootsOfUnity (n : ℕ) K → (W ⟶ W))
    (β : Ω) (hβ : β ^ (n : ℕ) = algebraMap X.functionField Ω
      (j.functionFieldMap hj (M.ffEquiv (w.val : F)))) :
    let a := j.functionFieldMap hj (M.ffEquiv (w.val : F))
    let f := X.fromSpecStalk (genericPoint X)
    let e := baseToFunctionField (j ≫ M.toBase)
    ∀ (b : Spec (.of (AdjoinRoot (Polynomial.X ^ (n : ℕ) - Polynomial.C a))) ⟶ W.left),
      b ≫ W.hom = kummerAffineRootProjection (n : ℕ) a ≫ f →
      (∀ ζ, kummerAffineScaleMap (n : ℕ) a (restrictRootsOfUnity e (n : ℕ) ζ) ≫ b =
        b ≫ (sc ζ).left) →
      let : IsSepClosed Ω := IsSepClosure.sep_closed X.functionField
      let : TopologicalSpace (rootsOfUnity (n : ℕ) K) := ⊥
      let η := Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω))
      let x := η ≫ f
      let χ := kummerMonodromyCharacter M (M.openBoundaryPlaces j) n w j hj
        (M.place_not_mem_openBoundaryPlaces j) hn x
      ∃ t : (FiniteEtale.fiber x).obj W, ∀ σ : Ω ≃ₐ[X.functionField] Ω,
        let g := FiniteEtale.fundamentalGroupHom f η
          (toAut (FiniteEtale.fiber η) (Ω ≃ₐ[X.functionField] Ω) σ)
        g.asIso.hom.app W t = (FiniteEtale.fiber x).map (sc (χ g)) t := by
  intro a f e b hb hScale closed discrete η x χ
  let q := affineKummerRootPoint (n : ℕ) a β hβ
  have hq : q ≫ kummerAffineRootProjection (n : ℕ) a = η :=
    affineKummerRootPoint_over (n : ℕ) a β hβ
  let z := q ≫ b
  have hz : z ≫ W.hom = x := by
    change (q ≫ b) ≫ W.hom = η ≫ f
    rw [Category.assoc, hb, ← Category.assoc, hq]
  let E := FiniteEtale.fiberObjEquivHom x W
  let t := E.symm (Over.homMk z hz)
  have ht : (E t).left = z := congrArg (fun u => u.left) (E.apply_symm_apply _)
  refine ⟨t, ?_⟩
  intro σ g
  apply E.injective
  apply Over.OverMorphism.ext
  have hG := FiniteEtale.fundamentalGroupHom_field_fiberLift f W σ t
  have hD := congrArg (fun u => u.left)
    (FiniteEtale.fiberObjEquivHom_naturality x (sc (χ g)) t)
  change (E (g.asIso.hom.app W t)).left =
    (E ((FiniteEtale.fiber x).map (sc (χ g)) t)).left
  change (E (g.asIso.hom.app W t)).left =
    Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ (E t).left at hG
  change (E t).left ≫ (sc (χ g)).left =
    (E ((FiniteEtale.fiber x).map (sc (χ g)) t)).left at hD
  rw [hG, ← hD, ht]
  have hscalar : algebraMap X.functionField Ω
      ((restrictRootsOfUnity e (n : ℕ) (χ g) : X.functionFieldˣ) : X.functionField)
      * β = σ β :=
    kummerMonodromyCharacter_generic_mul_root M (M.openBoundaryPlaces j) n w j hj
      (M.place_not_mem_openBoundaryPlaces j) β hβ hn σ
  have hqScale : q ≫ kummerAffineScaleMap (n : ℕ) a
      (restrictRootsOfUnity e (n : ℕ) (χ g)) =
    Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ q :=
    affineKummerRootPoint_scale_eq_fieldAut (n : ℕ) a β hβ σ _ hscalar
  change Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ (q ≫ b) =
    (q ≫ b) ≫ (sc (χ g)).left
  calc
    _ = (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ q) ≫ b :=
      (Category.assoc _ _ _).symm
    _ = (q ≫ kummerAffineScaleMap (n : ℕ) a (restrictRootsOfUnity e (n : ℕ) (χ g))) ≫ b :=
      congrArg (· ≫ b) hqScale.symm
    _ = q ≫ kummerAffineScaleMap (n : ℕ) a (restrictRootsOfUnity e (n : ℕ) (χ g)) ≫ b :=
      Category.assoc _ _ _
    _ = q ≫ b ≫ (sc (χ g)).left := congrArg (q ≫ ·) (hScale (χ g))
    _ = _ := (Category.assoc _ _ _).symm

end AlgebraicCurve.CurveModel.OpenKummer
