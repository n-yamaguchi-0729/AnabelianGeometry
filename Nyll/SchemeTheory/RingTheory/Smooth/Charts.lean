/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Extension.Generators
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.OrzechProperty
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Set
public import Nyll.SchemeTheory.RingTheory.Smooth.AlgebraFormallyEtaleFormallySmooth
public import Nyll.SchemeTheory.RingTheory.Localization.LocalAlgebraCriteria
public import Nyll.SchemeTheory.RingTheory.Smooth.DifferentialCriteria
import StacksFrontier.RingTheory.Smooth.JacobianCriterion
import StacksFrontier.RingTheory.Smooth.Normal
import Nyll.SchemeTheory.RingTheory.Differentials.Basic
import Nyll.SchemeTheory.RingTheory.Smooth.JacobianLocalization
import Nyll.SchemeTheory.RingTheory.Smooth.AnnihilatorControlAtFlatPrime

/-!
# Smooth affine charts and coordinates

Polynomial presentations, differential bases and localization construct smooth affine
charts with prescribed special-fibre equations. The minimal ambient chart also detects
specialization of smoothness over a DVR.
-/

@[expose] public section

section

namespace Algebra.FinitePresentation

open _root_.KaehlerDifferential _root_.TensorProduct _root_.MvPolynomial
open scoped TensorProduct

universe u v

theorem exists_surjective_aeval_det_pderiv_not_mem_of_basis_residueField
    {R : Type u} [CommRing R] {S : Type u} [CommRing S] [Algebra R S] [Algebra.FinitePresentation R
        S]
    (u : Ideal S) [u.IsPrime]
    {ι : Type} [Finite ι] (w : ι → S)
    (b₀ : Module.Basis ι u.ResidueField (u.ResidueField ⊗[S] Ω[S⁄R]))
    (hb₀ : ∀ i, b₀ i = (1 : u.ResidueField) ⊗ₜ[S] D R S (w i)) :
    ∃ (m : ℕ) (x : Fin m → S) (h : Fin m → MvPolynomial (ι ⊕ Fin m) R),
      Function.Surjective (MvPolynomial.aeval (Sum.elim w x) : MvPolynomial (ι ⊕ Fin m) R →ₐ[R] S) ∧
      (∀ a, MvPolynomial.aeval (Sum.elim w x) (h a) = 0) ∧
      MvPolynomial.aeval (Sum.elim w x)
        (Matrix.det (Matrix.of fun a b : Fin m => MvPolynomial.pderiv (Sum.inr b) (h a))) ∉ u := by
  classical
  obtain ⟨m, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R S)
  let x : Fin m → S := g ∘ X
  let P := MvPolynomial (ι ⊕ Fin m) R
  let f : P →ₐ[R] S := aeval (Sum.elim w x)
  have hf : Function.Surjective f := by
    have hx : Function.Surjective (aeval x : MvPolynomial (Fin m) R →ₐ[R] S) :=
      (aeval_unique g) ▸ hg
    intro y
    obtain ⟨p, rfl⟩ := hx y
    exact ⟨rename Sum.inr p, aeval_rename Sum.inr (Sum.elim w x) p⟩
  let K := u.ResidueField
  let _ : Algebra P S := f.toRingHom.toAlgebra
  let _ : Algebra P K := ((algebraMap S K).comp f.toRingHom).toAlgebra
  have : IsScalarTower R P S := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  have : IsScalarTower P S K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let I := RingHom.ker (algebraMap P S)
  let M : Matrix I (Fin m) K :=
    Matrix.of fun r b => algebraMap P K (pderiv (Sum.inr b) r.val)
  let d : P → K ⊗[S] (S ⊗[P] Ω[P⁄R]) :=
    fun p => (1 : K) ⊗ₜ[S] ((1 : S) ⊗ₜ[P] D R P p)
  let F := (mapBaseChange R P S).baseChange K
  let _ : Module P K := Algebra.toModule
  let proj : K ⊗[S] (S ⊗[P] Ω[P⁄R]) →ₗ[K] (Fin m → K) :=
    LinearMap.pi fun b => (((Algebra.linearMap P K).comp
      (pderiv (R := R) (Sum.inr b : ι ⊕ Fin m)).liftKaehlerDifferential).liftBaseChange K).comp
        (AlgebraTensorModule.cancelBaseChange P S K K Ω[P⁄R]).toLinearMap
  have hproj (p : P) (b : Fin m) :
      proj (d p) b = algebraMap P K (pderiv (Sum.inr b) p) := by
    simp only [proj, d, LinearMap.pi_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
    erw [LinearMap.liftBaseChange_one_tmul, LinearMap.comp_apply,
      Derivation.liftKaehlerDifferential_comp_D, Algebra.linearMap_apply]
  -- Lift the chosen basis. Projection onto the extra coordinates kills this section.
  let L := b₀.constr K (fun i => d (X (Sum.inl i)))
  have hFL : F.comp L = LinearMap.id := by
    apply b₀.ext
    intro i
    unfold L
    rw [LinearMap.comp_apply, Module.Basis.constr_basis, LinearMap.id_apply, hb₀]
    simp only [F, d, LinearMap.baseChange_tmul, mapBaseChange_tmul, one_smul, map_D]
    change (1 : K) ⊗ₜ[S] D R S (aeval (Sum.elim w x) (X (Sum.inl i))) = _
    simp only [aeval_X, Sum.elim_inl]
  have hL : proj.comp L = 0 := by
    apply b₀.ext
    intro i
    funext b
    simp only [L, LinearMap.comp_apply, Module.Basis.constr_basis, hproj,
      pderiv_X_of_ne Sum.inl_ne_inr, map_zero, LinearMap.zero_apply, Pi.zero_apply]
  have hrange : (LinearMap.ker F).map proj = Submodule.span K (Set.range M.row) := by
    have hs : Function.Surjective (algebraMap P S) := hf
    dsimp only [F]
    rw [ker_baseChange_mapBaseChange_of_surjective hs, Submodule.map_span, ← Set.range_comp]
    have hrow : (fun r : I => proj (d r.val)) = M.row := by
      funext r b
      exact hproj _ _
    exact congrArg (fun v : I → Fin m → K => Submodule.span K (Set.range v)) hrow
  have hspan : Submodule.span K (Set.range M.row) = ⊤ := by
    rw [← hrange, ← (Pi.basisFun K (Fin m)).span_eq]
    apply le_antisymm
    · rw [Module.Basis.span_eq]
      exact le_top
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, rfl⟩
    let y := d (X (Sum.inr b))
    refine ⟨y - L (F y), ?_, ?_⟩
    · apply LinearMap.mem_ker.mpr
      rw [map_sub, ← LinearMap.comp_apply, hFL, LinearMap.id_apply, sub_self]
    · rw [map_sub, ← LinearMap.comp_apply, hL, LinearMap.zero_apply, sub_zero, Pi.basisFun_apply]
      funext j
      dsimp only [y]
      rw [hproj]
      by_cases heq : b = j
      · subst j
        rw [pderiv_X_self, map_one, Pi.single_eq_same]
      · rw [pderiv_X_of_ne (Sum.inr_injective.ne heq), map_zero, Pi.single_eq_of_ne (Ne.symm heq)]
  obtain ⟨e, he⟩ :=
    Stacks.Smooth.JacobianCriterion.exists_isUnit_det_submatrix_of_span_eq_top M hspan
  refine ⟨m, x, fun j => (e j).val, hf, fun j => (e j).property, ?_⟩
  intro hmem
  have hz := Ideal.algebraMap_residueField_eq_zero.mpr hmem
  apply he.ne_zero
  let N : Matrix (Fin m) (Fin m) P :=
    Matrix.of fun i j => pderiv (Sum.inr j) (e i).val
  change (N.map (algebraMap P K)).det = 0
  exact ((algebraMap P K).map_det N).symm.trans hz

end Algebra.FinitePresentation

end

section

open Algebra KaehlerDifferential MvPolynomial

universe u

/-- First impose the equations and then invert their chosen Jacobian minor.
The variables omitted by the minor index a differential basis on the chart. -/
theorem MvPolynomial.exists_isStandardSmooth_algHom_isUnit_det_pderiv_basis_kaehlerDifferential
    {R : Type u} [CommRing R] {ι : Type} [Finite ι] {m : ℕ} (h : Fin m →
      MvPolynomial (ι ⊕ Fin m) R) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R C) (φ : MvPolynomial (ι ⊕ Fin m) R →ₐ[R] C),
      Algebra.IsStandardSmooth R C ∧
      (∀ a, φ (h a) = 0) ∧
      IsUnit (φ (Matrix.det (Matrix.of fun a b : Fin m => MvPolynomial.pderiv (Sum.inr b) (h a)))) ∧
      (∀ (B : Type u) [CommRing B] [Algebra R B] (ψ : MvPolynomial (ι ⊕ Fin m) R →ₐ[R] B),
          (∀ a, ψ (h a) = 0) →
          IsUnit (ψ (Matrix.det (Matrix.of fun a b : Fin m => MvPolynomial.pderiv (Sum.inr b) (h
              a)))) →
          ∃ χ : C →ₐ[R] B, χ.comp φ = ψ) ∧
      ∃ b : Module.Basis ι C Ω[C⁄R], ∀ i, b i = D R C (φ (MvPolynomial.X (Sum.inl i))) := by
  let I := Ideal.span (Set.range h)
  let A := MvPolynomial (ι ⊕ Fin m) R ⧸ I
  let P : PreSubmersivePresentation R A (ι ⊕ Fin m) (Fin m) :=
    { toPresentation := Presentation.naive (v := h)
      map := Sum.inr
      map_inj := Sum.inr_injective }
  let M := Matrix.of fun a b : Fin m => pderiv (Sum.inr b) (h a)
  let q : MvPolynomial (ι ⊕ Fin m) R →ₐ[R] A := Ideal.Quotient.mkₐ R I
  have jac : P.jacobian = q M.det := by
    have matrix : P.jacobiMatrix = M.transpose := by
      apply Matrix.ext
      intro i j
      exact P.jacobiMatrix_apply i j
    rw [P.jacobian_eq_jacobiMatrix_det, matrix, Matrix.det_transpose]
    rfl
  let C := Localization.Away P.jacobian
  let φ : MvPolynomial (ι ⊕ Fin m) R →ₐ[R] C := (IsScalarTower.toAlgHom R A C).comp q
  let Q := P.jacobianLocalizationPresentation
  refine ⟨C, inferInstance, inferInstance, φ, Q.isStandardSmooth, ?_, ?_, ?_, ?_⟩
  · intro j
    have eq : q (h j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))
    rw [show φ (h j) = algebraMap A C (q (h j)) from rfl, eq, map_zero]
  · change IsUnit (algebraMap A C (q M.det))
    rw [← jac]
    exact IsLocalization.Away.algebraMap_isUnit P.jacobian
  · intro B _ _ ψ hψ hu
    have hk : I ≤ RingHom.ker ψ.toRingHom := Ideal.span_le.mpr (Set.range_subset_iff.mpr
      fun i => (RingHom.mem_ker (f := ψ.toRingHom)).mpr (hψ i))
    let l : A →ₐ[R] B := Ideal.Quotient.liftₐ I ψ fun _ hz => RingHom.mem_ker.mp (hk hz)
    have hl : IsUnit (l P.jacobian) := by
      rw [jac]
      exact hu
    refine ⟨IsLocalization.Away.liftAlgHom P.jacobian hl, ?_⟩
    exact AlgHom.ext fun x => IsLocalization.Away.lift_eq P.jacobian hl (q x)
  · let i : ι → Unit ⊕ (ι ⊕ Fin m) := fun k => Sum.inr (Sum.inl k)
    have inj : Function.Injective i := Sum.inr_injective.comp Sum.inl_injective
    have comp : IsCompl (Set.range i) (Set.range Q.map) := by
      refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
      · rintro _ ⟨k, rfl⟩ ⟨(_ | j), eq⟩
        · exact Sum.inl_ne_inr eq
        · exact Sum.inr_ne_inl (Sum.inr.inj eq)
      · rw [codisjoint_iff, _root_.eq_top_iff]
        rintro (u | (k | j)) _
        · exact Or.inr ⟨Sum.inl u, rfl⟩
        · exact Or.inl ⟨k, rfl⟩
        · exact Or.inr ⟨Sum.inr j, rfl⟩
    exact ⟨Q.basisKaehlerOfIsCompl inj comp, Q.basisKaehlerOfIsCompl_apply inj comp⟩

end

section

open KaehlerDifferential

universe u v

/-- The chosen coordinates kill the relative differential module. The two
standard smooth algebras therefore have an étale comparison. -/
theorem Algebra.Etale.of_basis_eq_D
    {R : Type u} [CommRing R] {S : Type u} [CommRing S] [Algebra R S] [Algebra.Smooth R S]
    {ι : Type v} [Finite ι] (x : ι → S) (b : Module.Basis ι S Ω[S⁄R]) (hb : ∀ i, b i = D R S (x i))
    [Algebra (MvPolynomial ι R) S] [IsScalarTower R (MvPolynomial ι R) S]
    (hx : ∀ i, algebraMap (MvPolynomial ι R) S (MvPolynomial.X i) = x i) :
    Algebra.Etale (MvPolynomial ι R) S := by
  let P := MvPolynomial ι R
  have hzero : KaehlerDifferential.map R P S S = 0 := by
    refine b.ext fun i => ?_
    rw [hb, map_D, Algebra.algebraMap_self_apply, ← hx, Derivation.map_algebraMap,
      LinearMap.zero_apply]
  have : Algebra.FormallyUnramified P S := by
    apply (Algebra.formallyUnramified_iff _ _).mpr
    apply subsingleton_of_forall_eq 0
    intro z
    obtain ⟨w, rfl⟩ := KaehlerDifferential.map_surjective R P S z
    exact DFunLike.congr_fun hzero w
  cases subsingleton_or_nontrivial S with
  | inl _ => infer_instance
  | inr _ =>
    have : Algebra.IsStandardSmooth R S :=
      Algebra.IsStandardSmooth.of_basis_kaehlerDifferential b
        (Set.range_subset_iff.mpr fun i => ⟨x i, (hb i).symm⟩)
    have : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card ι) R S := by
      rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth]
      let _ : Fintype ι := Fintype.ofFinite ι
      rw [rank_eq_card_basis b, Nat.card_eq_fintype_card]
    have : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card ι) R P :=
      Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial R ι
    exact Algebra.Etale.of_formallyUnramified_of_isStandardSmoothOfRelativeDimension
      (R := R) (Nat.card ι)

theorem Algebra.FormallySmooth.etale_aeval_of_basis_kaehlerDifferential
    {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
    [Algebra.FinitePresentation R A] [Algebra.FormallySmooth R A]
    {ι : Type u} [Finite ι] (a : ι → A)
    (b : Module.Basis ι A (Ω[A⁄R])) (hb : ∀ i, b i = KaehlerDifferential.D R A (a i)) :
    (MvPolynomial.aeval a : MvPolynomial ι R →ₐ[R] A).toRingHom.Etale := by
  let φ : MvPolynomial ι R →ₐ[R] A := MvPolynomial.aeval a
  let _ : Algebra (MvPolynomial ι R) A := φ.toRingHom.toAlgebra
  have : IsScalarTower R (MvPolynomial ι R) A :=
    IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have : Algebra.Smooth R A := ⟨inferInstance, inferInstance⟩
  exact RingHom.etale_algebraMap.mpr
    (Algebra.Etale.of_basis_eq_D a b hb fun i => MvPolynomial.aeval_X a i)

end

section

open MvPolynomial KaehlerDifferential
open scoped TensorProduct

universe u

/-- If the localized quotient map factors through an algebra that already
inverts the denominator, the second map is onto. -/
private theorem surjective_localized_factor {D S C : Type*} [CommRing D] [CommRing S]
    [CommRing C] (q : D →+* S) (hq : Function.Surjective q) (a : D)
    (j : D →+* C) (hj : IsUnit (j a)) (v : C →+* Localization.Away (q a))
    (hv : ∀ x, v (j x) = algebraMap S _ (q x)) :
    Function.Surjective v := by
  let l : Localization.Away a →+* C := IsLocalization.Away.lift a hj
  have eq : v.comp l = Localization.awayMap q a := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    refine RingHom.ext fun x => ?_
    change v (IsLocalization.Away.lift a hj (algebraMap D (Localization.Away a) x)) =
      Localization.awayMap q a (algebraMap D (Localization.Away a) x)
    rw [IsLocalization.Away.lift_eq, hv]
    exact (IsLocalization.map_eq _ x).symm
  have hs : Function.Surjective (Localization.awayMap q a) := by
    refine Localization.awayMap_surjective_iff.mpr fun y => ?_
    obtain ⟨x, hx⟩ := hq y
    exact ⟨x, 0, by rw [hx, pow_zero, one_mul]⟩
  intro y
  obtain ⟨x, hx⟩ := hs y
  exact ⟨l x, (DFunLike.congr_fun eq x).trans hx⟩

namespace Algebra

theorem exists_standardSmooth_chart_of_residueField_basis
    {R : Type u} [CommRing R] {S : Type u} [CommRing S] [Algebra R S] [Algebra.FinitePresentation R
        S]
    (u : Ideal S) [u.IsPrime]
    {ι : Type} [Finite ι] (w : ι → S)
    (b₀ : Module.Basis ι u.ResidueField (u.ResidueField ⊗[S] Ω[S⁄R]))
    (hb₀ : ∀ i, b₀ i = (1 : u.ResidueField) ⊗ₜ[S] D R S (w i)) :
    ∃ (g : S) (_ : g ∉ u) (C : Type u) (_ : CommRing C) (_ : Algebra R C)
      (_ : Algebra C (Localization.Away g)) (_ : IsScalarTower R C (Localization.Away g)),
      Algebra.IsStandardSmooth R C ∧ Function.Surjective (algebraMap C (Localization.Away g)) ∧
      ∃ (W : ι → C) (b : Module.Basis ι C Ω[C⁄R]),
        (∀ i, algebraMap C (Localization.Away g) (W i) = algebraMap S (Localization.Away g) (w i)) ∧
        (∀ i, b i = D R C (W i)) := by
  obtain ⟨m, x, h, onto, zero, good⟩ :=
    FinitePresentation.exists_surjective_aeval_det_pderiv_not_mem_of_basis_residueField u w b₀ hb₀
  let q : MvPolynomial (ι ⊕ Fin m) R →ₐ[R] S := aeval (Sum.elim w x)
  let a := (Matrix.of fun i j : Fin m => pderiv (Sum.inr j) (h i)).det
  let A := Localization.Away (q a)
  obtain ⟨C, _, _, j, std, _, hj, lift, b, hb⟩ :=
    MvPolynomial.exists_isStandardSmooth_algHom_isUnit_det_pderiv_basis_kaehlerDifferential h
  let q' := (IsScalarTower.toAlgHom R S A).comp q
  have vanish (i : Fin m) : q' (h i) = 0 := by
    change algebraMap S A (aeval (Sum.elim w x) (h i)) = 0
    rw [zero i, map_zero]
  obtain ⟨v, hv⟩ := lift A q' vanish (IsLocalization.Away.algebraMap_isUnit (S := A) (q a))
  let _ : Algebra C A := v.toRingHom.toAlgebra
  have : IsScalarTower R C A := IsScalarTower.of_algebraMap_eq fun r => (v.commutes r).symm
  have evaluate (p : MvPolynomial (ι ⊕ Fin m) R) : v (j p) = algebraMap S A (q p) :=
    DFunLike.congr_fun hv p
  have surj := surjective_localized_factor q.toRingHom onto a j.toRingHom hj v.toRingHom evaluate
  refine ⟨q a, good, C, inferInstance, inferInstance, inferInstance, inferInstance, std, surj,
    fun i => j (X (Sum.inl i)), b, ?_, hb⟩
  intro i
  exact (evaluate (X (Sum.inl i))).trans (congrArg (algebraMap S A) (aeval_X (Sum.elim w x)
    (Sum.inl i)))

end Algebra

end

section

open TensorProduct KaehlerDifferential

namespace SchemeTheory.SmoothCharts

/-- Compare the two paths from the original differentials to a fibre. -/
private noncomputable def flatten {A S M N : Type*} [CommRing A] [CommRing S] [Algebra A S]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module S N]
    (Q : Type*) [CommRing Q] [Algebra A Q] [Algebra S Q] [IsScalarTower A S Q]
    (e : S ⊗[A] M ≃ₗ[S] N) : Q ⊗[S] N ≃ₗ[Q] Q ⊗[A] M :=
  (AlgebraTensorModule.congr (LinearEquiv.refl Q Q) e.symm).trans
    (AlgebraTensorModule.cancelBaseChange A S Q Q M)

private theorem flatten_one {A S M N : Type*} [CommRing A] [CommRing S] [Algebra A S]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module S N]
    (Q : Type*) [CommRing Q] [Algebra A Q] [Algebra S Q] [IsScalarTower A S Q]
    (e : S ⊗[A] M ≃ₗ[S] N) (x : M) :
    flatten Q e ((1 : Q) ⊗ₜ[S] e ((1 : S) ⊗ₜ[A] x)) = (1 : Q) ⊗ₜ[A] x := by
  simp only [flatten, LinearEquiv.trans_apply, AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply, AlgebraTensorModule.cancelBaseChange_tmul,
    one_smul]

private theorem fibre_rank_at_prime {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
    (p : Ideal T) [p.IsPrime] :
    Module.finrank p.ResidueField
      (p.ResidueField ⊗[Localization.AtPrime p] Ω[Localization.AtPrime p⁄R]) =
      Module.finrank p.ResidueField (p.ResidueField ⊗[T] Ω[T⁄R]) := by
  have : Algebra.FormallyEtale T (Localization.AtPrime p) :=
    Algebra.FormallyEtale.of_isLocalization (M := p.primeCompl)
  exact (flatten p.ResidueField
    (tensorKaehlerEquivOfFormallyEtale R T (Localization.AtPrime p))).finrank_eq

end SchemeTheory.SmoothCharts

open SchemeTheory.SmoothCharts

universe u

/-- A quotient with smooth target cannot lose equations without a drop
in the rank of the differentials. Clear a common annihilator of its kernel
to spread the equality to a principal open. -/
theorem Algebra.exists_notMem_map_ker_eq_bot_of_surjective_of_isSmoothAt_of_finrank_le
    {k : Type u} [CommRing k] [IsNoetherianRing k] {B : Type u} [CommRing B] [Algebra k
      B] [Algebra.FiniteType k B]
    {B' : Type u} [CommRing B'] [Algebra k B'] (ψ : B →ₐ[k] B') (hψ : Function.Surjective ψ)
    (v' : Ideal B') [v'.IsPrime] (v : Ideal B) [v.IsPrime] (hv' : v'.comap ψ.toRingHom = v)
    (hsm : Algebra.IsSmoothAt k v')
    (hrank : Module.finrank v.ResidueField (v.ResidueField ⊗[B] Ω[B⁄k]) ≤
      Module.finrank v'.ResidueField (v'.ResidueField ⊗[B'] Ω[B'⁄k])) :
    ∃ t : B, t ∉ v ∧ (RingHom.ker ψ.toRingHom).map (algebraMap B (Localization.Away t)) = ⊥ := by
  subst v
  let v := Ideal.comap ψ.toRingHom v'
  let P := Localization.AtPrime v
  let Q := Localization.AtPrime v'
  let _ : Algebra B B' := ψ.toRingHom.toAlgebra
  have : IsScalarTower k B B' := IsScalarTower.of_algebraMap_eq fun c => (ψ.commutes c).symm
  have : v'.LiesOver v := ⟨rfl⟩
  let _ : Algebra P Q := Localization.AtPrime.algebraOfLiesOver v v'
  have : IsScalarTower k P Q := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply k B P, ← IsScalarTower.algebraMap_apply B P Q,
      ← IsScalarTower.algebraMap_apply k B Q]
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have : Algebra.FormallySmooth k Q := hsm
  have onto : Function.Surjective (algebraMap P Q) := by
    rw [Localization.AtPrime.algebraMap_eq v v']
    exact RingHom.surjective_localRingHom_of_surjective ψ.toRingHom hψ v'
  have zero : RingHom.ker (algebraMap P Q) = ⊥ := by
    apply Algebra.ker_algebraMap_eq_bot_of_formallySmooth_of_finrank_le (k := k) onto
    have : IsLocalHom (algebraMap P Q) := IsLocalHom.of_surjective _ onto
    let L := IsLocalRing.ResidueField Q
    let K := IsLocalRing.ResidueField P
    let e := (TensorProduct.AlgebraTensorModule.cancelBaseChange P Q L L Ω[P⁄k]).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange P K L L Ω[P⁄k]).symm
    rw [e.finrank_eq, Module.finrank_baseChange]
    rw [← fibre_rank_at_prime (R := k) v,
      ← fibre_rank_at_prime (R := k) v'] at hrank
    exact hrank
  have ker : (RingHom.ker ψ.toRingHom).map (algebraMap B P) = ⊥ := by
    rw [← zero, Localization.AtPrime.algebraMap_eq v v']
    exact (IsLocalization.ker_map Q ψ.toRingHom
      (v'.map_primeCompl_comap_of_surjective ψ.toRingHom hψ)).symm
  obtain ⟨t, ht⟩ := Submodule.exists_common_annihilator_of_fg_of_localization
    (T := P) v.primeCompl (RingHom.ker ψ.toRingHom) (IsNoetherian.noetherian _) 1
    (fun x hx => by rw [one_mul]; exact ((Ideal.map_eq_bot_iff_le_ker _).mp ker) hx)
  refine ⟨t, t.property, (Ideal.map_eq_bot_iff_le_ker _).mpr ?_⟩
  intro x hx
  apply (IsLocalization.map_eq_zero_iff (Submonoid.powers t.val) (Localization.Away t.val) x).mpr
  exact ⟨⟨t.val, Submonoid.mem_powers _⟩, by simpa only [mul_one] using ht x hx⟩

end

section
namespace SchemeTheory.SmoothCharts

open TensorProduct KaehlerDifferential

universe u

private noncomputable def kaehlerEquivOfSurjective {R : Type u} [CommRing R]
    (k : Type u) [Field k] [Algebra R k] (hk : Function.Surjective (algebraMap R k))
    (B : Type u) [CommRing B] [Algebra R B] [Algebra k B] [IsScalarTower R k B] :
    Ω[B⁄R] ≃ₗ[B] Ω[B⁄k] := by
  refine LinearEquiv.ofBijective (KaehlerDifferential.map R k B B)
    ⟨?_, map_surjective R k B⟩
  have := subsingleton_of_surjective R k hk
  rw [← LinearMap.ker_eq_bot, ← range_mapBaseChange]
  exact LinearMap.range_eq_bot.mpr (Subsingleton.elim _ _)

namespace ResidueBasis

open Stacks.Smooth.JacobianCriterion

/-- Select coordinates independently in the quotient space and in the subspace.
Their lifts span and the dimension formula makes them a basis. -/
private theorem split_coordinates {K V A T : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (v : A → V) (t : T → A)
    (hv : Submodule.span K (Set.range v) = ⊤) (W : Submodule K V)
    (hw : Submodule.span K (Set.range (v ∘ t)) = W) :
    ∃ (y : Fin (Module.finrank K (V ⧸ W)) → A) (z : Fin (Module.finrank K W) → T)
      (b : Module.Basis (Fin (Module.finrank K (V ⧸ W)) ⊕ Fin (Module.finrank K W)) K V),
      ∀ i, b i = v (Sum.elim y (t ∘ z) i) := by
  let w : T → W := fun j => ⟨v (t j), by
    rw [← hw]
    exact Submodule.subset_span ⟨j, rfl⟩⟩
  have hsub : Submodule.span K (Set.range w) = ⊤ := by
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top]
    exact hw
  have hquot : Submodule.span K (Set.range (W.mkQ ∘ v)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.map_span, hv, Submodule.map_top,
      LinearMap.range_eq_top.mpr W.mkQ_surjective]
  obtain ⟨z, _, hz⟩ := exists_embedding_basis_comp (Module.finBasis K W) w hsub
  obtain ⟨y, _, hy⟩ := exists_embedding_basis_comp (Module.finBasis K (V ⧸ W)) _ hquot
  let u := v ∘ Sum.elim y (t ∘ z)
  let U := Submodule.span K (Set.range u)
  have contains : W ≤ U := by
    have e := congrArg (Submodule.map W.subtype) hz
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at e
    rw [← e]
    exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inr j, rfl⟩)
  have onto : U.map W.mkQ = ⊤ := by
    rw [eq_top_iff, ← hy]
    dsimp only [U]
    rw [Submodule.map_span, ← Set.range_comp]
    exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩)
  have span : ⊤ ≤ U := by
    have h := congrArg (Submodule.comap W.mkQ) onto
    rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr contains,
      Submodule.comap_top] at h
    exact h.ge
  have li : LinearIndependent K u := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank span
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact W.finrank_quotient_add_finrank
  exact ⟨y, z, Module.Basis.mk li span, fun _ => Module.Basis.mk_apply _ _ _⟩

private theorem fibreBasis
    {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (k : Type u) [Field k] [Algebra R k] (hk : Function.Surjective (algebraMap R k))
    (J : Ideal A) [Algebra k (A ⧸ J)] [IsScalarTower R k (A ⧸ J)]
    (𝔭 : Ideal A) [𝔭.IsPrime] (𝔮 : Ideal (A ⧸ J)) [𝔮.IsPrime] (h𝔮 : 𝔮.comap (Ideal.Quotient.mk J) =
        𝔭) :
    ∃ (r n : ℕ) (yb : Fin r → A) (zb : Fin n → A), (∀ j, zb j ∈ J) ∧
      (∃ b₀ : Module.Basis (Fin r ⊕ Fin n) 𝔭.ResidueField (𝔭.ResidueField ⊗[A] Ω[A⁄R]),
        ∀ i, b₀ i = (1 : 𝔭.ResidueField) ⊗ₜ[A] D R A (Sum.elim yb zb i)) ∧
      (∃ b₁ : Module.Basis (Fin r ⊕ Fin n) 𝔮.ResidueField (𝔮.ResidueField ⊗[A ⧸ J] ((A ⧸ J) ⊗[A]
          Ω[A⁄R])),
        ∀ i, b₁ i = (1 : 𝔮.ResidueField) ⊗ₜ[A ⧸ J] ((1 : A ⧸ J) ⊗ₜ[A] D R A (Sum.elim yb zb i))) ∧
      Module.finrank 𝔮.ResidueField (𝔮.ResidueField ⊗[A ⧸ J] Ω[(A ⧸ J)⁄k]) = r := by
  have : 𝔮.LiesOver 𝔭 := ⟨h𝔮.symm⟩
  let _ : Algebra (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔮) :=
    Localization.AtPrime.algebraOfLiesOver 𝔭 𝔮
  let K := 𝔮.ResidueField
  let L := 𝔭.ResidueField
  let B := A ⧸ J
  let V := L ⊗[A] Ω[A⁄R]
  let U := K ⊗[B] (B ⊗[A] Ω[A⁄R])
  let d : A → U := fun x => (1 : K) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] D R A x)
  have span : Submodule.span K (Set.range d) = ⊤ := by
    have base := congrArg (fun P : Submodule A Ω[A⁄R] => (P.baseChange B).baseChange K)
      (span_range_derivation R A)
    simp only [Submodule.baseChange_top, Submodule.baseChange_span, ← Set.range_comp] at base
    exact base
  let I := RingHom.ker (algebraMap A B)
  let G := (mapBaseChange R A B).baseChange K
  have hs : Function.Surjective (algebraMap A B) := Ideal.Quotient.mk_surjective
  have rel : Submodule.span K (Set.range (d ∘ (Subtype.val : I → A))) = LinearMap.ker G :=
    (ker_baseChange_mapBaseChange_of_surjective (R := R) hs).symm
  obtain ⟨y, z, b, hb⟩ := split_coordinates d _ span _ rel
  let a := Sum.elim y (Subtype.val ∘ z)
  let v := fun i => (1 : L) ⊗ₜ[A] D R A (a i)
  let e := (AlgebraTensorModule.cancelBaseChange A L K K Ω[A⁄R]).trans
    (AlgebraTensorModule.cancelBaseChange A B K K Ω[A⁄R]).symm
  let F := (e.toLinearMap.restrictScalars L).comp (TensorProduct.mk L K V 1)
  have hF : F ∘ v = ⇑b := by
    funext i
    rw [hb]
    simp only [F, e, v, a, d, Function.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,
      LinearMap.restrictScalars_apply, TensorProduct.mk_apply, LinearEquiv.trans_apply]
    erw [AlgebraTensorModule.cancelBaseChange_tmul A L K (M := K) (N := Ω[A⁄R]), one_smul,
      AlgebraTensorModule.cancelBaseChange_symm_tmul A B K (M := K) (N := Ω[A⁄R])]
  have li : LinearIndependent L v := by
    apply LinearIndependent.of_comp F
    rw [hF]
    exact b.linearIndependent.restrict_scalars (by
      simp only [Algebra.smul_def, mul_one]
      exact (algebraMap L K).injective)
  have card := Module.finrank_eq_card_basis b
  rw [← e.finrank_eq, Module.finrank_baseChange] at card
  refine ⟨_, _, y, Subtype.val ∘ z, fun j => Ideal.Quotient.eq_zero_iff_mem.mp (z j).property,
    ⟨basisOfLinearIndependentOfCardEqFinrank' v li card.symm, ?_⟩, ⟨b, hb⟩, ?_⟩
  · exact fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' v li card.symm) i
  · have onto : Function.Surjective G :=
      LinearMap.baseChange_surjective K (mapBaseChange_surjective R A B hs)
    let changeBase := (kaehlerEquivOfSurjective k hk B).baseChange B K _ _
    exact ((LinearMap.quotKerEquivOfSurjective G onto).trans changeBase).finrank_eq.symm

end ResidueBasis

namespace LocalizedBasis

private theorem linIndep_of_basis_localizedModule
    {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
    (J : Ideal A) (t : A ⧸ J) {ι : Type} (w : ι → A)
    (bM : Module.Basis ι (Localization.Away t)
      (LocalizedModule (Submonoid.powers t) ((A ⧸ J) ⊗[A] Ω[A⁄R])))
    (hbM : ∀ i, bM i = LocalizedModule.mkLinearMap (Submonoid.powers t) ((A ⧸ J) ⊗[A] Ω[A⁄R])
      ((1 : A ⧸ J) ⊗ₜ[A] D R A (w i)))
    (S : Type u) [CommRing S] [Algebra A S] [Algebra R S] [IsScalarTower R A S]
    (M : Submonoid A) [IsLocalization M S]
    (ht : IsUnit (algebraMap (A ⧸ J) (S ⧸ J.map (algebraMap A S)) t)) :
    LinearIndependent (S ⧸ J.map (algebraMap A S))
      fun i : ι => (1 : S ⧸ J.map (algebraMap A S)) ⊗ₜ[S] D R S (algebraMap A S (w i)) := by
  let B := A ⧸ J
  let Q := S ⧸ J.map (algebraMap A S)
  let L := Localization.Away t
  let _ : Algebra L Q := (IsLocalization.Away.lift t (g := algebraMap B Q) ht).toAlgebra
  have : IsScalarTower B L Q :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.Away.lift_eq t ht x).symm
  have : Algebra.FormallyEtale A S := Algebra.FormallyEtale.of_isLocalization (M := M)
  let d := tensorKaehlerEquivOfFormallyEtale R A S
  let m := LocalizedModule.mkLinearMap (Submonoid.powers t) (B ⊗[A] Ω[A⁄R])
  let e := (IsLocalizedModule.isBaseChange (Submonoid.powers t) L m).equiv
  let f := (flatten (A := B) (S := L) (M := B ⊗[A] Ω[A⁄R])
    (N := LocalizedModule (Submonoid.powers t) (B ⊗[A] Ω[A⁄R])) Q e).trans
      (AlgebraTensorModule.cancelBaseChange A B Q Q Ω[A⁄R])
  apply LinearIndependent.of_comp (flatten Q d).toLinearMap
  convert ((Algebra.TensorProduct.basis Q bM).map f).linearIndependent using 1
  funext i
  have hd : d ((1 : S) ⊗ₜ[A] D R A (w i)) = D R S (algebraMap A S (w i)) := by
    rw [tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul, map_D]
  have he : e ((1 : L) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] D R A (w i))) = bM i := by
    rw [hbM]
    unfold e
    erw [IsBaseChange.equiv_tmul, one_smul]
  simp only [f, Function.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.map_apply,
    Algebra.TensorProduct.basis_apply, ← he, ← hd, LinearEquiv.trans_apply, flatten_one]
  have h := flatten_one (A := B) (S := L) (M := B ⊗[A] Ω[A⁄R])
    (N := LocalizedModule (Submonoid.powers t) (B ⊗[A] Ω[A⁄R])) Q e
      ((1 : B) ⊗ₜ[A] D R A (w i))
  rw [h]
  erw [AlgebraTensorModule.cancelBaseChange_tmul A B Q, one_smul]

end LocalizedBasis

namespace LocalizedCentre

private theorem centre_localized_smooth_and_rank
    (k : Type u) [CommRing k] [IsNoetherianRing k]
      (T : Type u) [CommRing T] [Algebra k T] [Algebra.FiniteType k T]
    (𝔮 : Ideal T) [𝔮.IsPrime] (hsmooth : Algebra.IsSmoothAt k 𝔮)
    (r : ℕ) (hrank : Module.finrank 𝔮.ResidueField (𝔮.ResidueField ⊗[T] Ω[T⁄k]) = r)
    (t : T) (ht : t ∉ 𝔮)
    (L : Type u) [CommRing L] [Algebra T L] [IsLocalization.Away t L]
    [Algebra k L] [IsScalarTower k T L] :
    ∃ (𝔮' : Ideal L) (_ : 𝔮'.IsPrime), 𝔮'.comap (algebraMap T L) = 𝔮 ∧
      Algebra.IsSmoothAt k 𝔮' ∧
      Module.finrank 𝔮'.ResidueField (𝔮'.ResidueField ⊗[L] Ω[L⁄k]) = r := by
  let p : PrimeSpectrum T := ⟨𝔮, inferInstance⟩
  have hp : p ∈ Set.range (PrimeSpectrum.comap (algebraMap T L)) := by
    rw [PrimeSpectrum.localization_away_comap_range L t]
    exact (PrimeSpectrum.mem_basicOpen t p).mpr ht
  obtain ⟨q, eq⟩ := hp
  have over : 𝔮 = q.asIdeal.comap (algebraMap T L) :=
    congrArg PrimeSpectrum.asIdeal eq.symm
  refine ⟨q.asIdeal, q.isPrime, over.symm, ?_, ?_⟩
  · change q ∈ Algebra.smoothLocus k L
    rw [← Algebra.smoothLocus_comap_of_isLocalization (R := k) (A := T) t, Set.mem_preimage, eq]
    exact hsmooth
  · have : q.asIdeal.LiesOver 𝔮 := ⟨over⟩
    let _ : Algebra (Localization.AtPrime 𝔮) (Localization.AtPrime q.asIdeal) :=
      Localization.AtPrime.algebraOfLiesOver 𝔮 q.asIdeal
    have : Algebra.FormallyEtale T L :=
      Algebra.FormallyEtale.of_isLocalization (M := Submonoid.powers t)
    let K := q.asIdeal.ResidueField
    let e := (flatten K (tensorKaehlerEquivOfFormallyEtale k T L)).trans
      (AlgebraTensorModule.cancelBaseChange T 𝔮.ResidueField K K Ω[T⁄k]).symm
    rw [e.finrank_eq, Module.finrank_baseChange, hrank]

end LocalizedCentre

namespace ChartTransport

theorem quot_rank
    {R : Type u} [CommRing R]
    (π : R) (k : Type u) [Field k] [Algebra R k] (hk : Function.Surjective (algebraMap R k))
    {C : Type u} [CommRing C] [Algebra R C]
    {r n : ℕ} (W : Fin r ⊕ Fin n → C) (b : Module.Basis (Fin r ⊕ Fin n) C Ω[C⁄R])
    (hb : ∀ i, b i = D R C (W i))
    (JC : Ideal C) (hJC : JC = Ideal.span (insert (algebraMap R C π) (Set.range (W ∘ Sum.inr))))
    [Algebra k (C ⧸ JC)] [IsScalarTower R k (C ⧸ JC)]
    (v : Ideal (C ⧸ JC)) [v.IsPrime] :
    Module.finrank v.ResidueField (v.ResidueField ⊗[C ⧸ JC] Ω[(C ⧸ JC)⁄k]) ≤ r := by
  let K := v.ResidueField
  let B := C ⧸ JC
  let I := RingHom.ker (algebraMap C B)
  let V := K ⊗[C] Ω[C⁄R]
  let relations : Submodule K V :=
    Submodule.span K (Set.range fun x : I => (1 : K) ⊗ₜ[C] D R C x.val)
  let a := Algebra.TensorProduct.basis K b
  have : Module.Finite K V := Module.Finite.of_basis a
  have le : Submodule.span K (Set.range (⇑a ∘ Sum.inr)) ≤ relations := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    have hj : W (Sum.inr j) ∈ JC := by
      rw [hJC]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
    refine Submodule.subset_span ⟨⟨W (Sum.inr j), Ideal.Quotient.eq_zero_iff_mem.mpr hj⟩, ?_⟩
    simp only [Function.comp_apply, a, Algebra.TensorProduct.basis_apply, hb]
  have bound := Submodule.finrank_mono le
  rw [finrank_span_eq_card (a.linearIndependent.comp Sum.inr Sum.inr_injective),
    Fintype.card_fin] at bound
  have dim := relations.finrank_quotient_add_finrank
  rw [Module.finrank_eq_card_basis a, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at dim
  have onto : Function.Surjective (algebraMap C B) := Ideal.Quotient.mk_surjective
  obtain ⟨e⟩ := nonempty_baseChange_linearEquiv_quotient_span_tmul_D_of_surjective
    (R := R) (R' := K) onto
  let changeBase := (kaehlerEquivOfSurjective k hk B).baseChange B K _ _
  rw [(changeBase.symm.trans e).finrank_eq]
  change Module.finrank K (V ⧸ relations) ≤ r
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left bound _).trans dim.le)

/-- Extend the coefficient map to the tensor product, then forget scalars along
the induced inclusion of quotient rings. -/
private theorem independent_over_comap {C S M ι : Type*} [CommRing C] [CommRing S] [Algebra C S]
    [AddCommGroup M] [Module S M] [Module C M] [IsScalarTower C S M]
    (I : Ideal C) (J : Ideal S) (eq : J.comap (algebraMap C S) = I) (v : ι → M)
    (hv : LinearIndependent (S ⧸ J) (fun i => (1 : S ⧸ J) ⊗ₜ[S] v i)) :
    LinearIndependent (C ⧸ I) (fun i => (1 : C ⧸ I) ⊗ₜ[C] v i) := by
  let σ := Ideal.quotientMap J (algebraMap C S) eq.ge
  let _ : Algebra (C ⧸ I) (S ⧸ J) := σ.toAlgebra
  let N := (S ⧸ J) ⊗[S] M
  let _ : Module S N := inferInstance
  let _ : Module (C ⧸ I) N := Module.compHom N σ
  let _ : SMul (C ⧸ I) N := (Module.compHom N σ).toSMul
  have t₁ : IsScalarTower (C ⧸ I) (S ⧸ J) N := IsScalarTower.of_compHom _ _ _
  let _ : Module C N := Module.compHom N (algebraMap C S)
  let _ : SMul C N := (Module.compHom N (algebraMap C S)).toSMul
  have : IsScalarTower C S N := IsScalarTower.of_compHom C S N
  have t₂ : IsScalarTower C (C ⧸ I) N := by
    apply IsScalarTower.of_algebraMap_smul
    intro c x
    change σ (Ideal.Quotient.mk I c) • x = algebraMap C S c • x
    rw [show σ (Ideal.Quotient.mk I c) = Ideal.Quotient.mk J (algebraMap C S c) from
      Ideal.quotientMap_mk]
    exact algebraMap_smul (S ⧸ J) _ _
  let f : M →ₗ[C] N := (TensorProduct.mk S (S ⧸ J) M 1).restrictScalars C
  have inj : Function.Injective (fun a : C ⧸ I => a • (1 : S ⧸ J)) := by
    simp only [Algebra.smul_def, mul_one]
    exact (show Function.Injective σ from Ideal.quotientMap_injective' eq.le)
  apply LinearIndependent.of_comp (f.liftBaseChange (C ⧸ I))
  simp only [Function.comp_def, LinearMap.liftBaseChange_tmul, one_smul]
  exact hv.restrict_scalars inj

/-- Extension to a principal open commutes with contraction in the localized square. -/
private theorem contract_away {C B D S : Type*} [CommRing C] [CommRing B] [CommRing D]
    [CommRing S] [Algebra C D] [Algebra B S] (c : C) (q : C →+* B) (q' : D →+* S)
    [IsLocalization.Away c D] [IsLocalization.Away (q c) S]
    (sq : ∀ x, q' (algebraMap C D x) = algebraMap B S (q x)) (I : Ideal B) :
    (I.map (algebraMap B S)).comap q' = (I.comap q).map (algebraMap C D) := by
  apply le_antisymm
  · let J := (I.map (algebraMap B S)).comap q'
    change J ≤ _
    rw [← IsLocalization.map_under (Submonoid.powers c) D J, Ideal.map_le_iff_le_comap]
    intro x hx
    change q' (algebraMap C D x) ∈ I.map (algebraMap B S) at hx
    rw [sq, IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (q c))] at hx
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hx
    rw [Ideal.mem_comap, IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers c)]
    refine ⟨c ^ n, ⟨n, rfl⟩, ?_⟩
    change q (c ^ n * x) ∈ I
    rw [map_mul, map_pow]
    exact hn
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_comap, sq]
    exact Ideal.mem_map_of_mem _ (show q x ∈ I from hx)

theorem finalTransport
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) {A : Type u} [CommRing A] [Algebra R A]
    (J : Ideal A) (𝔭 : Ideal A) [𝔭.IsPrime]
    {r n : ℕ} (yb : Fin r → A) (zb : Fin n → A)
    (g₁ : A) (hg₁ : g₁ ∉ 𝔭) (C : Type u) [CommRing C] [Algebra R C]
    [Algebra C (Localization.Away g₁)] [IsScalarTower R C (Localization.Away g₁)]
    (hCstd : Algebra.IsStandardSmooth R C) (hθ : Function.Surjective (algebraMap C
        (Localization.Away g₁)))
    (W : Fin r ⊕ Fin n → C) (b : Module.Basis (Fin r ⊕ Fin n) C Ω[C⁄R])
    (hW : ∀ i, algebraMap C (Localization.Away g₁) (W i) = algebraMap A (Localization.Away g₁)
        (Sum.elim yb zb i))
    (hb : ∀ i, b i = D R C (W i))
    (c : C) (a : A) (ha : a ∉ 𝔭) (hca : algebraMap C (Localization.Away g₁) c = algebraMap A
        (Localization.Away g₁) a)
    (hIdeal : (Ideal.comap (algebraMap C (Localization.Away g₁)) (J.map (algebraMap A
        (Localization.Away g₁)))).map
        (algebraMap C (Localization.Away c)) =
      (Ideal.span (insert (algebraMap R C π) (Set.range (W ∘ Sum.inr)))).map (algebraMap C
          (Localization.Away c)))
    (g₂ : A) (hg₂a : g₂ ∣ a)
    (hlinS : ∀ (S : Type u) [CommRing S] [Algebra A S] [Algebra R S] [IsScalarTower R A S]
      (M : Submonoid A) [IsLocalization M S],
      IsUnit (algebraMap A S g₂) →
      LinearIndependent (S ⧸ J.map (algebraMap A S))
        fun j : Fin n => (1 : S ⧸ J.map (algebraMap A S)) ⊗ₜ[S] D R S (algebraMap A S (zb j))) :
    ∃ (g : A) (_ : g ∉ 𝔭) (r n : ℕ) (C : Type u) (_ : CommRing C) (_ : Algebra R C)
      (_ : Algebra C (Localization.Away g)) (_ : IsScalarTower R C (Localization.Away g)),
      Algebra.Smooth R C ∧ Function.Surjective (algebraMap C (Localization.Away g)) ∧
      ∃ (y : Fin r → C) (z : Fin n → C) (b : Module.Basis (Fin r ⊕ Fin n) C Ω[C⁄R]),
        (∀ i, b (Sum.inl i) = D R C (y i)) ∧ (∀ j, b (Sum.inr j) = D R C (z j)) ∧
        Ideal.comap (algebraMap C (Localization.Away g)) (J.map (algebraMap A (Localization.Away
            g))) =
          Ideal.span (insert (algebraMap R C π) (Set.range z)) ∧
        LinearIndependent (C ⧸ Ideal.span (insert (algebraMap R C π) (Set.range z)))
          fun j : Fin n => (1 : C ⧸ Ideal.span (insert (algebraMap R C π) (Set.range z))) ⊗ₜ[C]
            D R (Localization.Away g) (algebraMap C (Localization.Away g) (z j)) := by
  let B := Localization.Away g₁
  let D := Localization.Away c
  let S := Localization.Away (g₁ * a)
  let U := Localization.Away (algebraMap A B a)
  let e := IsLocalization.algEquiv (Submonoid.powers (g₁ * a)) U S
  let _ : Algebra B S := (e.toRingEquiv.toRingHom.comp (algebraMap B U)).toAlgebra
  have tower : IsScalarTower A B S := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    change algebraMap A S x = e (algebraMap B U (algebraMap A B x))
    rw [← IsScalarTower.algebraMap_apply, e.commutes]
  have : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply R A S, IsScalarTower.algebraMap_apply R A B,
      IsScalarTower.algebraMap_apply A B S]
  let e' : U ≃ₐ[B] S := AlgEquiv.ofCommutes e.toRingEquiv fun _ => rfl
  let θ := IsScalarTower.toAlgHom R C B
  have : IsLocalization.Away (θ c) S := by
    change IsLocalization.Away (algebraMap C B c) S
    rw [hca]
    exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (algebraMap A B a)) e'
  let φ := IsLocalization.Away.mapₐ D S θ c
  let _ : Algebra D S := φ.toRingHom.toAlgebra
  have : IsScalarTower R D S := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have square (x : C) : algebraMap D S (algebraMap C D x) = algebraMap B S (θ x) := by
    change IsLocalization.Away.mapₐ D S θ c (algebraMap C D x) = _
    rw [IsLocalization.Away.mapₐ_apply]
    exact IsLocalization.map_eq _ _
  let w := algebraMap C D ∘ W
  have eq : (J.map (algebraMap A S)).comap (algebraMap D S) =
      Ideal.span (insert (algebraMap R D π) (Set.range (w ∘ Sum.inr))) := by
    erw [IsScalarTower.algebraMap_eq A B S, ← Ideal.map_map,
      contract_away c θ.toRingHom (algebraMap D S) square, hIdeal,
      Ideal.map_span, Set.image_insert_eq, ← Set.range_comp, ← IsScalarTower.algebraMap_apply]
    rfl
  let b' := b.ofIsLocalizedModule D (Submonoid.powers c) (KaehlerDifferential.map R R C D)
  have basis (i) : b' i = KaehlerDifferential.D R D (w i) := by
    simp only [b', w, Module.Basis.ofIsLocalizedModule_apply, hb, map_D, Function.comp_apply]
  have : Algebra.IsStandardSmooth C D := Algebra.IsStandardSmooth.localization_away c
  have : Algebra.IsStandardSmooth R D := Algebra.IsStandardSmooth.trans R C D
  refine ⟨g₁ * a, 𝔭.primeCompl.mul_mem hg₁ ha, r, n, D, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    (show Function.Surjective φ from IsLocalization.Away.mapₐ_surjective_of_surjective c hθ),
      w ∘ Sum.inl, w ∘ Sum.inr,
    b', fun i => basis (.inl i), fun j => basis (.inr j), eq, ?_⟩
  apply independent_over_comap _ _ eq
  have z (j : Fin n) : algebraMap D S (w (.inr j)) = algebraMap A S (zb j) := by
    change algebraMap D S (algebraMap C D (W (.inr j))) = _
    rw [square]
    change algebraMap B S (algebraMap C B (W (.inr j))) = _
    rw [hW, Sum.elim_inr, ← IsScalarTower.algebraMap_apply]
  simp only [Function.comp_apply]
  convert hlinS S (Submonoid.powers (g₁ * a))
    (IsLocalization.Away.isUnit_of_dvd _ (hg₂a.trans (dvd_mul_left a g₁))) using 1
  funext j
  rw [z]


/-- Choose one denominator on both sides of a quotient chart. Multiplying
by a lift of the denominator clears the fraction and incorporates a second
prescribed principal open at the same time. -/
private theorem common_open {A C U : Type*} [CommRing A] [CommRing C] [CommRing U]
    [Algebra A U] (g : A) [IsLocalization.Away g U] (f : C →+* U)
    (onto : Function.Surjective f) (P : Ideal U) [P.IsPrime]
    (d : A) (hd : algebraMap A U d ∉ P) (x : C) (hx : f x ∉ P) :
    ∃ (c : C) (a : A), x ∣ c ∧ d ∣ a ∧ f c = algebraMap A U a ∧ algebraMap A U a ∉ P := by
  obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj g (f x)
  obtain ⟨u, hu⟩ := onto ((algebraMap A U g) ^ n * algebraMap A U d)
  have good : f x * (algebraMap A U g) ^ n ∉ P := by
    rw [mul_comm, Ideal.unit_mul_mem_iff_mem _ ((IsLocalization.Away.algebraMap_isUnit g).pow n)]
    exact hx
  refine ⟨x * u, y * d, dvd_mul_right _ _, dvd_mul_left _ _, ?_, ?_⟩
  · rw [map_mul, hu, ← mul_assoc, hy, map_mul]
  · rw [map_mul, ← hy]
    exact P.primeCompl.mul_mem good hd

/-- If the kernel vanishes after localization downstairs, the two ideals
upstairs agree wherever that denominator is invertible. -/
private theorem same_ideal_away {C L : Type*} [CommRing C] [CommRing L] {I H : Ideal C}
    (le : I ≤ H) (q : C ⧸ I →+* L) (hz : H ≤ RingHom.ker (q.comp (Ideal.Quotient.mk I)))
    (x : C) (vanish : (RingHom.ker q).map
      (algebraMap (C ⧸ I) (Localization.Away (Ideal.Quotient.mk I x))) = ⊥)
    (c : C) (hc : x ∣ c) :
    H.map (algebraMap C (Localization.Away c)) = I.map (algebraMap C (Localization.Away c)) := by
  let S := Localization.Away c
  let m := Ideal.Quotient.mk I
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.map_mono le)
  intro y hy
  have h : m y ∈ RingHom.ker q := hz hy
  have zero := (Ideal.map_eq_bot_iff_le_ker _).mp vanish h
  rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff (Submonoid.powers (m x))] at zero
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := zero
  have rel : x ^ n * y ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
    exact hn
  have mem := Ideal.mem_map_of_mem (algebraMap C S) rel
  rw [map_mul, map_pow] at mem
  have unit : IsUnit (algebraMap C S x) := IsLocalization.Away.isUnit_of_dvd c hc
  exact (Ideal.unit_mul_mem_iff_mem (I.map (algebraMap C S)) (unit.pow n)).mp mem

end ChartTransport

end SchemeTheory.SmoothCharts

namespace Algebra

open SchemeTheory.SmoothCharts
open _root_.KaehlerDifferential _root_.TensorProduct _root_.MvPolynomial
open scoped TensorProduct

universe u v

theorem exists_smooth_surjective_localizationAway_basis_kaehlerDifferential_comap_eq_span
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
    {A : Type u} [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (J : Ideal A) (hπJ : algebraMap R A π ∈ J)
    [Algebra (IsLocalRing.ResidueField R) (A ⧸ J)] [IsScalarTower R (IsLocalRing.ResidueField R) (A
        ⧸ J)]
    (𝔭 : Ideal A) [𝔭.IsPrime]
    (𝔮 : Ideal (A ⧸ J)) [𝔮.IsPrime] (h𝔮 : 𝔮.comap (Ideal.Quotient.mk J) = 𝔭)
    (hsmooth : Algebra.IsSmoothAt (IsLocalRing.ResidueField R) 𝔮)
    (hfree : (⟨𝔮, ‹_›⟩ : PrimeSpectrum (A ⧸ J)) ∈ Module.freeLocus (A ⧸ J) ((A ⧸ J) ⊗[A] Ω[A⁄R])) :
    ∃ (g : A) (_ : g ∉ 𝔭) (r n : ℕ) (C : Type u) (_ : CommRing C) (_ : Algebra R C)
      (_ : Algebra C (Localization.Away g)) (_ : IsScalarTower R C (Localization.Away g)),
      Algebra.Smooth R C ∧ Function.Surjective (algebraMap C (Localization.Away g)) ∧
      ∃ (y : Fin r → C) (z : Fin n → C) (b : Module.Basis (Fin r ⊕ Fin n) C Ω[C⁄R]),
        (∀ i, b (Sum.inl i) = D R C (y i)) ∧ (∀ j, b (Sum.inr j) = D R C (z j)) ∧
        Ideal.comap (algebraMap C (Localization.Away g)) (J.map (algebraMap A (Localization.Away
            g))) =
          Ideal.span (insert (algebraMap R C π) (Set.range z)) ∧
        LinearIndependent (C ⧸ Ideal.span (insert (algebraMap R C π) (Set.range z)))
          fun j : Fin n => (1 : C ⧸ Ideal.span (insert (algebraMap R C π) (Set.range z))) ⊗ₜ[C]
            D R (Localization.Away g) (algebraMap C (Localization.Away g) (z j)) := by
  let k := IsLocalRing.ResidueField R
  let T := A ⧸ J
  have surj : Function.Surjective (algebraMap R k) := Ideal.Quotient.mk_surjective
  have : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.FiniteType k T := Algebra.FiniteType.of_restrictScalars_finiteType R k T
  -- The free locus and the ambient presentation give two principal opens.
  obtain ⟨r, n, y, z, hz, ⟨a, ha⟩, ⟨a', ha'⟩, rank⟩ :=
    ResidueBasis.fibreBasis k surj J 𝔭 𝔮 h𝔮
  let w := Sum.elim y z
  obtain ⟨t, ht, basis, hbase⟩ :=
    Module.FinitePresentation.exists_notMem_basis_localizedModule_of_basis_residueField_tensor
      𝔮 hfree (fun i => (1 : T) ⊗ₜ[A] D R A (w i)) a' ha'
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective t
  obtain ⟨g, hg, C, _, _, _, _, std, onto, W, b, lift, hb⟩ :=
    exists_standardSmooth_chart_of_residueField_basis
      𝔭 w a ha
  let U := Localization.Away g
  let f := IsScalarTower.toAlgHom R C U
  let H := (J.map (algebraMap A U)).comap f.toRingHom
  let I := Ideal.span (insert (algebraMap R C π) (Set.range (W ∘ Sum.inr)))
  have pi : algebraMap R C π ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have le : I ≤ H := by
    apply Ideal.span_le.mpr
    rintro _ (rfl | ⟨j, rfl⟩)
    · change algebraMap C U (algebraMap R C π) ∈ J.map (algebraMap A U)
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R A U]
      exact Ideal.mem_map_of_mem _ hπJ
    · change algebraMap C U (W (.inr j)) ∈ J.map (algebraMap A U)
      rw [lift]
      exact Ideal.mem_map_of_mem _ (hz j)
  -- Factor the chart map through the special fibre and change scalars to k.
  let B := C ⧸ I
  have kills : IsLocalRing.maximalIdeal R ≤ RingHom.ker (algebraMap R B) := by
    rw [hπ, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
      IsScalarTower.algebraMap_apply R C B]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr pi
  let _ : Algebra k B :=
    (Ideal.Quotient.lift (IsLocalRing.maximalIdeal R) (algebraMap R B)
      (fun x hx => kills hx)).toAlgebra
  have : IsScalarTower R k B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType k B := Algebra.FiniteType.of_restrictScalars_finiteType R k B
  let m := Ideal.Quotient.mkₐ R J
  let L := Localization.Away (m g)
  let h := IsLocalization.Away.mapₐ U L m g
  have square (x : A) : h (algebraMap A U x) = algebraMap T L (m x) := by
    rw [IsLocalization.Away.mapₐ_apply]
    exact IsLocalization.map_eq _ _
  have ann : J.map (algebraMap A U) ≤ RingHom.ker h.toRingHom := by
    refine Ideal.map_le_iff_le_comap.mpr ?_
    intro x hx
    change h (algebraMap A U x) = 0
    rw [square, show m x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  have zero : H ≤ RingHom.ker (h.comp f).toRingHom := fun _ hx => ann hx
  let q : B →ₐ[k] L := (Ideal.Quotient.liftₐ I (h.comp f)
    (fun _ hx => zero (le hx))).extendScalarsOfSurjective surj
  have eval (x : C) : q (Ideal.Quotient.mk I x) = h (f x) := rfl
  have qsurj : Function.Surjective q := by
    have hs : Function.Surjective h :=
      IsLocalization.Away.mapₐ_surjective_of_surjective g Ideal.Quotient.mk_surjective
    intro x
    obtain ⟨y, rfl⟩ := hs x
    obtain ⟨c, rfl⟩ := onto y
    exact ⟨Ideal.Quotient.mk I c, eval c⟩
  -- Equality of the ideals holds on a third open by the local kernel criterion.
  have good : m g ∉ 𝔮 := by
    rw [← h𝔮] at hg
    exact hg
  obtain ⟨Q, _, over, smooth, size⟩ :=
    LocalizedCentre.centre_localized_smooth_and_rank k T 𝔮 hsmooth r rank (m g) good L
  let v := Q.comap q.toRingHom
  have : v.IsPrime := Ideal.comap_isPrime _ _
  have bound := ChartTransport.quot_rank π k surj W b hb I rfl v
  obtain ⟨u, hu, vanish⟩ :=
    exists_notMem_map_ker_eq_bot_of_surjective_of_isSmoothAt_of_finrank_le
      q qsurj Q v rfl smooth (bound.trans size.ge)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
  let P := Q.comap h.toRingHom
  have : P.IsPrime := Ideal.comap_isPrime _ _
  have test (s : A) : algebraMap A U s ∈ P ↔ m s ∈ 𝔮 := by
    change h (algebraMap A U s) ∈ Q ↔ _
    rw [square, ← over, Ideal.mem_comap]
  obtain ⟨c, a₀, hc, hd, eq, outside⟩ :=
    ChartTransport.common_open g f.toRingHom onto P d (mt (test d).mp ht) x hu
  have ha₀ : a₀ ∉ 𝔭 := by
    rw [← h𝔮]
    exact mt (test a₀).mpr outside
  have ideals := ChartTransport.same_ideal_away le q.toRingHom zero x vanish c hc
  refine ChartTransport.finalTransport π J 𝔭 y z g hg C std onto W b lift hb c a₀ ha₀ eq
    ideals d hd ?_
  intro S _ _ _ _ M _ unit
  have invertible : IsUnit (algebraMap T (S ⧸ J.map (algebraMap A S)) (m d)) :=
    unit.map (algebraMap S (S ⧸ J.map (algebraMap A S)))
  exact (LocalizedBasis.linIndep_of_basis_localizedModule J (m d) w basis hbase S M
    invertible).comp Sum.inr Sum.inr_injective

end Algebra

end

section

open TensorProduct KaehlerDifferential SchemeTheory.SmoothCharts

universe u

/-- At a point of a smooth ambient algebra over a DVR the local ring is a domain.
Thus equations vanishing near a generalization still vanish in that local ring. -/
private theorem smooth_quotient_at_specialization
    {R C T : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing C] [CommRing T] [Algebra R C] [Algebra R T] [Algebra.Smooth R C]
    (f : C →ₐ[R] T) (hf : Function.Surjective f) (p : Ideal T) [p.IsPrime]
    (q : Ideal T) [q.IsPrime] (le : q ≤ p) (t : C) (ht : f t ∉ q)
    (zero : (RingHom.ker f.toRingHom).map (algebraMap C (Localization.Away t)) = ⊥) :
    Algebra.IsSmoothAt R p := by
  let v := p.comap f.toRingHom
  let P := Localization.AtPrime v
  let Q := Localization.AtPrime p
  have normal := Algebra.isNormalRing_of_smooth R C (IsNormalRing.of_isIntegrallyClosed R)
  have : IsDomain P := ((normal.isLocalization v.primeCompl P).of_isLocalRing).1
  have survives : algebraMap C P t ≠ 0 := by
    intro h
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff v.primeCompl P t).mp h
    have prod : f s.val * f t ∈ q := by
      rw [← map_mul, hs, map_zero]
      exact q.zero_mem
    exact s.property (le ((Ideal.IsPrime.mem_or_mem ‹q.IsPrime› prod).resolve_right ht))
  have atPoint : (RingHom.ker f.toRingHom).map (algebraMap C P) = ⊥ := by
    refine (Ideal.map_eq_bot_iff_le_ker _).mpr ?_
    intro x hx
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers t) (Localization.Away t) x).mp
        ((Ideal.map_eq_bot_iff_le_ker _).mp zero hx)
    have prod : t ^ n * x = 0 := hn
    have eq := congrArg (algebraMap C P) prod
    rw [map_mul, map_pow, map_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ survives)
  let g := Localization.localRingHom v p f.toRingHom rfl
  have injective : Function.Injective g := by
    apply (RingHom.injective_iff_ker_eq_bot g).mpr
    exact (IsLocalization.ker_map Q f.toRingHom
      (p.map_primeCompl_comap_of_surjective f.toRingHom hf)).trans atPoint
  let j : P →ₐ[R] Q :=
    { g with
      commutes' := fun r => by
        rw [IsScalarTower.algebraMap_apply R C P, IsScalarTower.algebraMap_apply R T Q]
        change Localization.localRingHom v p f.toRingHom rfl (algebraMap C P (algebraMap R C r)) = _
        rw [Localization.localRingHom_to_map]
        exact congrArg (algebraMap T Q) (f.commutes r) }
  have : Algebra.FormallySmooth R P := Algebra.FormallySmooth.comp R C P
  exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective j ⟨injective,
    RingHom.surjective_localRingHom_of_surjective f.toRingHom hf p⟩)

/-- Choose an ambient chart of minimal rank at the special point. The rank
assumption makes the chart an isomorphism near the general point. -/
theorem Algebra.isSmoothAt_of_le_of_finrank_tensorProduct_kaehlerDifferential_eq
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {A : Type u} [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (p q : Ideal A) [p.IsPrime] [q.IsPrime] (hqp : q ≤ p) [Algebra.IsSmoothAt R q]
    (h : Module.finrank p.ResidueField (p.ResidueField ⊗[A] Ω[A⁄R]) =
      Module.finrank q.ResidueField (q.ResidueField ⊗[A] Ω[A⁄R])) :
    Algebra.IsSmoothAt R p := by
  let K := p.ResidueField
  let V := K ⊗[A] Ω[A⁄R]
  let d : A → V := fun x => (1 : K) ⊗ₜ[A] D R A x
  have span : Submodule.span K (Set.range d) = ⊤ := by
    have base := congrArg (fun P : Submodule A Ω[A⁄R] => P.baseChange K)
      (span_range_derivation R A)
    rw [Submodule.baseChange_span, Submodule.baseChange_top, ← Set.range_comp] at base
    exact base
  obtain ⟨w, li, full⟩ :=
    Stacks.Smooth.JacobianCriterion.exists_embedding_basis_comp (Module.finBasis K V) d span
  have : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨g, hg, C, _, _, _, _, std, onto, _, b, _, _⟩ :=
    Algebra.exists_standardSmooth_chart_of_residueField_basis
      p w (Module.Basis.mk li full.ge) (fun i => Module.Basis.mk_apply _ _ i)
  let T := Localization.Away g
  let f := IsScalarTower.toAlgHom R C T
  obtain ⟨q', _, eq, sm, rank⟩ :=
    LocalizedCentre.centre_localized_smooth_and_rank R A q inferInstance (Module.finrank K V)
      h.symm g (fun hq => hg (hqp hq)) T
  let v := q'.comap f.toRingHom
  have : v.IsPrime := Ideal.comap_isPrime _ _
  have dim : Module.finrank v.ResidueField (v.ResidueField ⊗[C] Ω[C⁄R]) =
      Module.finrank K V := by
    rw [Module.finrank_eq_card_basis (Algebra.TensorProduct.basis v.ResidueField b),
      Fintype.card_fin]
  obtain ⟨t, ht, vanishes⟩ :=
    Algebra.exists_notMem_map_ker_eq_bot_of_surjective_of_isSmoothAt_of_finrank_le
      f onto q' v rfl sm (dim.trans rank.symm).le
  let p' := p.map (algebraMap A T)
  have disj := (Ideal.disjoint_powers_iff_notMem_of_isPrime g).mpr hg
  have prime : p'.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) T p inferInstance disj
  have le : q' ≤ p' := by
    rw [← IsLocalization.map_under (Submonoid.powers g) T q']
    exact Ideal.map_mono (eq.le.trans hqp)
  have smooth := smooth_quotient_at_specialization f onto p' q' le t ht vanishes
  have pt : PrimeSpectrum.comap (algebraMap A T) ⟨p', prime⟩ = ⟨p, inferInstance⟩ :=
    PrimeSpectrum.ext (IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g)
      T inferInstance disj)
  change (⟨p', prime⟩ : PrimeSpectrum T) ∈ Algebra.smoothLocus R T at smooth
  rw [← Algebra.smoothLocus_comap_of_isLocalization (R := R) (A := A) g,
    Set.mem_preimage, pt] at smooth
  exact smooth

end
