/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Flat.Basic
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineParameterRealization
public import Nyll.SchemeTheory.RingTheory.FinitePresentation.AffinePresentationBaseChange
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Tangent rigidity of the marked isomorphism parameters -/

@[expose] public section

/-!
# Derivations from infinitesimal marked affine isomorphisms

The second coordinate of an endomorphism lift to the dual numbers is a derivation.
The lift and its derivation extend from a domain to its function field.
-/

namespace DualNumber

open scoped BigOperators

variable {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
variable [Algebra K A] [Algebra K B]

/-- Apply an algebra homomorphism to both coordinates of a dual number. -/
def mapAlgHom (f : A →ₐ[K] B) : DualNumber A →ₐ[K] DualNumber B where
  toFun x := (f x.fst, f x.snd)
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_add' x y := TrivSqZeroExt.ext (map_add f x.fst y.fst) (map_add f x.snd y.snd)
  map_mul' x y := by
    refine TrivSqZeroExt.ext (map_mul f x.fst y.fst) ?_
    change f (x.fst * y.snd + x.snd * y.fst) = f x.fst * f y.snd + f x.snd * f y.fst
    rw [map_add, map_mul, map_mul]
  commutes' k := by
    rw [TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.algebraMap_eq_inl']
    exact TrivSqZeroExt.ext (f.commutes k) (map_zero f)

@[simp] theorem fst_mapAlgHom (f : A →ₐ[K] B) (x : DualNumber A) :
    (mapAlgHom f x).fst = f x.fst := rfl

@[simp] theorem snd_mapAlgHom (f : A →ₐ[K] B) (x : DualNumber A) :
    (mapAlgHom f x).snd = f x.snd := rfl

/-- A linearly independent family of geometric sections detects its dual-number
coordinates. This applies separately to the forward and inverse generator images. -/
theorem coordinates_eq_of_sum_mul_inl_eq {ι : Type*} [Fintype ι]
    (g : ι → A) (hg : LinearIndependent K g) {x y : ι → DualNumber K}
    (h : ∑ i, mapAlgHom (Algebra.ofId K A) (x i) * TrivSqZeroExt.inl (g i) =
      ∑ i, mapAlgHom (Algebra.ofId K A) (y i) * TrivSqZeroExt.inl (g i)) : x = y := by
  have hf : ∑ i, (x i).fst • g i = ∑ i, (y i).fst • g i := by
    simpa only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul, fst_mapAlgHom,
      TrivSqZeroExt.fst_inl, Algebra.ofId_apply, Algebra.smul_def]
      using congrArg TrivSqZeroExt.fst h
  have hs : ∑ i, (x i).snd • g i = ∑ i, (y i).snd • g i := by
    simpa only [TrivSqZeroExt.snd_sum, DualNumber.snd_mul, fst_mapAlgHom, snd_mapAlgHom,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, Algebra.ofId_apply, Algebra.smul_def,
      mul_zero, zero_add] using congrArg TrivSqZeroExt.snd h
  funext i
  exact TrivSqZeroExt.ext (Fintype.linearIndependent_iffₛ.mp hg _ _ hf i)
    (Fintype.linearIndependent_iffₛ.mp hg _ _ hs i)

/-- The second coordinate of an algebra homomorphism that reduces to the identity. -/
def derivationOfIdentityLift (f : A →ₐ[K] DualNumber A)
    (hf : (TrivSqZeroExt.fstHom K A A).comp f = AlgHom.id K A) : Derivation K A A where
  toLinearMap := ((TrivSqZeroExt.sndHom A A).restrictScalars K).comp f.toLinearMap
  map_one_eq_zero' := by
    change (f 1).snd = 0
    rw [map_one, TrivSqZeroExt.snd_one]
  leibniz' a b := by
    have ha : (f a).fst = a := DFunLike.congr_fun hf a
    have hb : (f b).fst = b := DFunLike.congr_fun hf b
    change (f (a * b)).snd = a * (f b).snd + b * (f a).snd
    rw [map_mul, DualNumber.snd_mul, ha, hb, mul_comm (f a).snd b]

@[simp] theorem derivationOfIdentityLift_apply (f : A →ₐ[K] DualNumber A)
    (hf : (TrivSqZeroExt.fstHom K A A).comp f = AlgHom.id K A) (a : A) :
    derivationOfIdentityLift f hf a = (f a).snd := rfl

/-- If the derivation vanishes, the lift is the constant lift. -/
theorem identityLift_eq_inl_of_derivation_eq_zero (f : A →ₐ[K] DualNumber A)
    (hf : (TrivSqZeroExt.fstHom K A A).comp f = AlgHom.id K A)
    (h : derivationOfIdentityLift f hf = 0) : f = TrivSqZeroExt.inlAlgHom K A A := by
  ext1 a
  apply TrivSqZeroExt.ext
  · exact DFunLike.congr_fun hf a
  · exact DFunLike.congr_fun h a

open scoped nonZeroDivisors

/-- An infinitesimal endomorphism of an affine ring extends to any localization. -/
theorem exists_localization_identityLift
    {S : Type*} [CommRing S] [Algebra A S] [Algebra K S] [IsScalarTower K A S]
    (W : Submonoid A) [IsLocalization W S]
    (f : A →ₐ[K] DualNumber A)
    (hf : (TrivSqZeroExt.fstHom K A A).comp f = AlgHom.id K A) :
    ∃ g : S →ₐ[K] DualNumber S,
      (TrivSqZeroExt.fstHom K S S).comp g = AlgHom.id K S ∧
      ∀ a : A, g (algebraMap A S a) = mapAlgHom (IsScalarTower.toAlgHom K A S) (f a) := by
  let j : A →ₐ[K] S := IsScalarTower.toAlgHom K A S
  let g : A →ₐ[K] DualNumber S := (mapAlgHom j).comp f
  have hfst (a : A) : (g a).fst = algebraMap A S a := by
    change j (f a).fst = j a
    exact congrArg j (DFunLike.congr_fun hf a)
  have hg (a : W) : IsUnit (g a) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hfst]
    exact IsLocalization.map_units S a
  let extendedLift : S →ₐ[K] DualNumber S := IsLocalization.liftAlgHom hg
  have hLift (a : A) : extendedLift (algebraMap A S a) = g a := IsLocalization.lift_eq hg a
  have hReduction : (TrivSqZeroExt.fstHom K S S).comp extendedLift = AlgHom.id K S := by
    apply IsLocalization.algHom_ext W
    apply AlgHom.ext
    intro a
    change (extendedLift (algebraMap A S a)).fst = algebraMap A S a
    rw [hLift, hfst]
  exact ⟨extendedLift, hReduction, hLift⟩

/-- A lift on a local ring agrees with the lift in the function field after
applying the inclusion in both coordinates. -/
theorem localization_identityLift_map_compatible
    {S T : Type*} [CommRing S] [CommRing T] [Algebra A S] [Algebra A T]
    [Algebra S T] [Algebra K S] [Algebra K T] [IsScalarTower K A S]
    [IsScalarTower K A T] [IsScalarTower K S T] [IsScalarTower A S T]
    (W : Submonoid A) [IsLocalization W S]
    (f : A →ₐ[K] DualNumber A) (localLift : S →ₐ[K] DualNumber S)
    (fieldLift : T →ₐ[K] DualNumber T)
    (hLocal : ∀ a : A, localLift (algebraMap A S a) =
      mapAlgHom (IsScalarTower.toAlgHom K A S) (f a))
    (hField : ∀ a : A, fieldLift (algebraMap A T a) =
      mapAlgHom (IsScalarTower.toAlgHom K A T) (f a)) (s : S) :
    (fieldLift (algebraMap S T s)).snd = algebraMap S T (localLift s).snd := by
  let j : S →ₐ[K] T := IsScalarTower.toAlgHom K S T
  have hMap (a : A) : j (algebraMap A S a) = algebraMap A T a :=
    (IsScalarTower.algebraMap_apply A S T a).symm
  have h : fieldLift.comp j = (mapAlgHom j).comp localLift := by
    apply IsLocalization.algHom_ext W
    apply AlgHom.ext
    intro a
    change fieldLift (j (algebraMap A S a)) = mapAlgHom j (localLift (algebraMap A S a))
    rw [hMap, hLocal, hField]
    exact TrivSqZeroExt.ext (hMap (f a).fst).symm (hMap (f a).snd).symm
  exact congrArg TrivSqZeroExt.snd (DFunLike.congr_fun h s)

/-- When the infinitesimal coordinate vanishes on affine sections at a mark,
it also vanishes at that mark on every element of its local ring. -/
theorem snd_localization_lift_vanishes_of_snd_vanishes
    {S : Type*} [CommRing S] [Algebra A S] [Algebra K S] [IsScalarTower K A S]
    (W : Submonoid A) [IsLocalization W S]
    (f : A →ₐ[K] DualNumber A) (g : S →ₐ[K] DualNumber S)
    (hg : (TrivSqZeroExt.fstHom K S S).comp g = AlgHom.id K S)
    (hLift : ∀ a : A, g (algebraMap A S a) = mapAlgHom (IsScalarTower.toAlgHom K A S) (f a))
    (q : S →ₐ[K] B) (hq : ∀ a : A, q (algebraMap A S (f a).snd) = 0) (s : S) :
    q (g s).snd = 0 := by
  have h : (mapAlgHom q).comp g = (TrivSqZeroExt.inlAlgHom K B B).comp q := by
    apply IsLocalization.algHom_ext W
    apply AlgHom.ext
    intro a
    change mapAlgHom q (g (algebraMap A S a)) = TrivSqZeroExt.inl (q (algebraMap A S a))
    apply TrivSqZeroExt.ext
    · exact congrArg q (DFunLike.congr_fun hg (algebraMap A S a))
    · rw [hLift]
      exact hq a
  exact congrArg TrivSqZeroExt.snd (DFunLike.congr_fun h s)

/-- An infinitesimal endomorphism of an affine domain induces a derivation of its
function field, with the prescribed second coordinate on the affine ring. -/
theorem exists_fractionField_derivation_of_identityLift
    {F : Type*} [IsDomain A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Algebra K F] [IsScalarTower K A F]
    (f : A →ₐ[K] DualNumber A)
    (hf : (TrivSqZeroExt.fstHom K A A).comp f = AlgHom.id K A) :
    ∃ δ : Derivation K F F, ∀ a : A, δ (algebraMap A F a) = algebraMap A F (f a).snd := by
  obtain ⟨g, hg, hLift⟩ := exists_localization_identityLift (S := F) A⁰ f hf
  refine ⟨derivationOfIdentityLift g hg, fun a => ?_⟩
  exact congrArg TrivSqZeroExt.snd (hLift a)

end DualNumber

noncomputable section

open MvPolynomial
open scoped TensorProduct BigOperators

universe u

namespace AnabelianGeometry.WeightFiltration

section DualBases

variable {K C : Type u} [Field K] [CommRing C] [Algebra K C]

/-- Evaluate a scalar-extended affine ring in dual numbers of the original ring. -/
private def dualNumberBaseChange : DualNumber K ⊗[K] C →ₐ[K] DualNumber C := by
  let scalars := DualNumber.mapAlgHom (Algebra.ofId K C)
  let : Algebra (DualNumber K) (DualNumber C) := scalars.toRingHom.toAlgebra
  have : IsScalarTower K (DualNumber K) (DualNumber C) :=
    IsScalarTower.of_algebraMap_eq' scalars.comp_algebraMap.symm
  exact (AlgHom.liftEquiv K (DualNumber K) C (DualNumber C)
    (TrivSqZeroExt.inlAlgHom K C C)).restrictScalars K

private theorem dualNumberBaseChange_tmul (s : DualNumber K) (c : C) :
    dualNumberBaseChange (s ⊗ₜ[K] c) =
      DualNumber.mapAlgHom (Algebra.ofId K C) s * TrivSqZeroExt.inl c := by
  unfold dualNumberBaseChange
  simp only [AlgHom.restrictScalars_apply, AlgHom.liftEquiv_tmul, Algebra.smul_def]
  rfl

private def dualMark (q : C →ₐ[K] K) : DualNumber K ⊗[K] C →ₐ[DualNumber K] DualNumber K :=
  AlgHom.liftEquiv K (DualNumber K) C (DualNumber K)
    ((TrivSqZeroExt.inlAlgHom K K K).comp q)

private theorem dualMark_on_base (q : C →ₐ[K] K) (c : C) :
    dualMark q (Algebra.TensorProduct.includeRight c) = algebraMap K (DualNumber K) (q c) := by
  change dualMark q ((1 : DualNumber K) ⊗ₜ[K] c) = _
  change dualMark q ((1 : DualNumber K) ⊗ₜ[K] c) = (TrivSqZeroExt.inlAlgHom K K K) (q c)
  simp only [dualMark, AlgHom.liftEquiv_tmul, one_smul, AlgHom.comp_apply]

private theorem dualMark_push (q : C →ₐ[K] K) (z : DualNumber K ⊗[K] C) :
    DualNumber.mapAlgHom q (dualNumberBaseChange z) = dualMark q z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s c =>
      rw [dualNumberBaseChange_tmul, map_mul]
      rw [dualMark, AlgHom.liftEquiv_tmul, smul_eq_mul]
      apply congrArg₂ (· * ·)
      · exact TrivSqZeroExt.ext (q.commutes s.fst) (q.commutes s.snd)
      · exact TrivSqZeroExt.ext rfl (map_zero q)

private theorem dualNumberBaseChange_smul_base (s : DualNumber K) (c : C) :
    dualNumberBaseChange (s • Algebra.TensorProduct.includeRight (R := K) (A := DualNumber K) c) =
      DualNumber.mapAlgHom (Algebra.ofId K C) s * TrivSqZeroExt.inl c := by
  change dualNumberBaseChange (s • ((1 : DualNumber K) ⊗ₜ[K] c)) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, dualNumberBaseChange_tmul]

end DualBases

section OneDirection

variable {K A B I J Marks : Type u} [Field K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] [Fintype I] [Fintype J]

omit [Fintype I] in
private theorem hom_eq_of_eq_on_affine_generators (a : I → A)
    (ha : Function.Surjective (aeval a : MvPolynomial I K →ₐ[K] A))
    {C : Type u} [CommRing C] [Algebra K C] {f g : A →ₐ[K] C}
    (h : ∀ i, f (a i) = g (a i)) : f = g := by
  have hc : f.comp (aeval a) = g.comp (aeval a) := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa only [AlgHom.comp_apply, aeval_X] using h i
  apply AlgHom.ext
  intro w
  obtain ⟨z, rfl⟩ := ha w
  exact DFunLike.congr_fun hc z

omit [Fintype J] in
private theorem boundedMarkedLift_eq_constant
    (a : I → A) (b : J → B) (p : Marks → A →ₐ[K] K) (q : Marks → B →ₐ[K] K)
    (e : A ≃ₐ[K] B) (lift : A →ₐ[K] DualNumber B)
    (hred : (TrivSqZeroExt.fstHom K B B).comp lift = e.toAlgHom)
    (hspan : ∀ i, (lift (a i)).snd ∈ Submodule.span K (Set.range b))
    (inverse : J → I → K) (hinverse : ∀ j, e.symm (b j) = ∑ i, inverse j i • a i)
    (hmark : ∀ m, (DualNumber.mapAlgHom (q m)).comp lift =
      (TrivSqZeroExt.inlAlgHom K K K).comp (p m))
    (hDerivation : ∀ δ : Derivation K B B,
      (∀ j, δ (b j) ∈ Submodule.span K (Set.range b)) →
      (∀ m z, q m (δ z) = 0) → δ = 0) :
    lift = (TrivSqZeroExt.inlAlgHom K B B).comp e.toAlgHom := by
  let relativeLift := lift.comp e.symm.toAlgHom
  have hRelative : (TrivSqZeroExt.fstHom K B B).comp relativeLift = AlgHom.id K B := by
    apply AlgHom.ext
    intro z
    change (lift (e.symm z)).fst = z
    exact (DFunLike.congr_fun hred (e.symm z)).trans (e.apply_symm_apply z)
  let δ := DualNumber.derivationOfIdentityLift relativeLift hRelative
  have hBounded (j : J) : δ (b j) ∈ Submodule.span K (Set.range b) := by
    change (lift (e.symm (b j))).snd ∈ Submodule.span K (Set.range b)
    rw [hinverse, map_sum, TrivSqZeroExt.snd_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul, TrivSqZeroExt.snd_smul]
    exact Submodule.smul_mem _ _ (hspan i)
  have hMarked (m : Marks) (z : B) : q m (δ z) = 0 := by
    change q m (lift (e.symm z)).snd = 0
    exact congrArg TrivSqZeroExt.snd (DFunLike.congr_fun (hmark m) (e.symm z))
  have hc := DualNumber.identityLift_eq_inl_of_derivation_eq_zero relativeLift hRelative
    (hDerivation δ hBounded hMarked)
  apply AlgHom.ext
  intro z
  change lift z = TrivSqZeroExt.inl (e z)
  have hz := DFunLike.congr_fun hc (e z)
  change lift (e.symm (e z)) = TrivSqZeroExt.inl (e z) at hz
  rwa [e.symm_apply_apply] at hz

private theorem lift_snd_generator_mem {w : J → DualNumber K} (b : J → B) :
    (∑ j, DualNumber.mapAlgHom (Algebra.ofId K B) (w j) * TrivSqZeroExt.inl (b j)).snd ∈
      Submodule.span K (Set.range b) := by
  rw [TrivSqZeroExt.snd_sum]
  apply Submodule.sum_mem
  intro j _
  simp only [DualNumber.snd_mul, DualNumber.fst_mapAlgHom, DualNumber.snd_mapAlgHom,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl, mul_zero, zero_add, Algebra.ofId_apply,
    ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end OneDirection

section GeometricParameterRigidity

variable {R K A B A' B' I J Marks C₀ D₀ : Type u}
  [CommRing R] [Field K] [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
  [Algebra R K] [Algebra R A] [Algebra R B]
  [Algebra R A'] [Algebra R B'] [Algebra K A'] [Algebra K B']
  [IsScalarTower R K A'] [IsScalarTower R K B']
  [Fintype I] [Fintype J] [Fintype C₀] [Fintype D₀]

private theorem affinePresentation_baseChange_geometricDualNumber
    {C C' T : Type u} [CommRing C] [CommRing C']
    [Algebra R C] [Algebra R C'] [Algebra K C'] [IsScalarTower R K C']
    (c : T → C) (relations : Finset (MvPolynomial T R))
    (g : C →ₐ[R] C')
    (h : Function.Surjective (aeval (g ∘ c) : MvPolynomial T K →ₐ[K] C'))
    (hker : RingHom.ker (aeval (g ∘ c) : MvPolynomial T K →ₐ[K] C').toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap R K) '' (↑relations : Set (MvPolynomial T R)))) :
    let i : C' →ₐ[K] DualNumber K ⊗[K] C' := Algebra.TensorProduct.includeRight
    let eval := (aeval (i ∘ g ∘ c) : MvPolynomial T (DualNumber K) →ₐ[DualNumber K]
      DualNumber K ⊗[K] C')
    Function.Surjective eval ∧ RingHom.ker eval.toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap R (DualNumber K)) ''
        (↑relations : Set (MvPolynomial T R))) := by
  classical
  let relationsK := relations.image (MvPolynomial.map (algebraMap R K))
  have hk : RingHom.ker (aeval (g ∘ c) : MvPolynomial T K →ₐ[K] C').toRingHom =
      Ideal.span (↑relationsK) := by
    simpa only [relationsK, Finset.coe_image] using hker
  have hMap : (MvPolynomial.map (algebraMap K (DualNumber K)) : MvPolynomial T K →
      MvPolynomial T (DualNumber K)) ∘ MvPolynomial.map (algebraMap R K) =
      MvPolynomial.map (algebraMap R (DualNumber K)) := by
    funext x
    change MvPolynomial.map (algebraMap K (DualNumber K))
      (MvPolynomial.map (algebraMap R K) x) = _
    rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq R K (DualNumber K)]
  obtain ⟨hs, hks⟩ := SchemeTheory.affinePresentation_baseChange
    (S := DualNumber K) (g ∘ c) relationsK h hk
  refine ⟨hs, hks.trans ?_⟩
  rw [Finset.coe_image, Set.image_image]
  exact congrArg (fun f : MvPolynomial T R → MvPolynomial T (DualNumber K) =>
    Ideal.span (f '' (↑relations : Set (MvPolynomial T R)))) hMap

private theorem boundedCoords_fst {C T : Type u} [CommRing C] [Algebra K C] [Fintype T]
    (c : T → C) (w : T → DualNumber K) :
    (∑ i, DualNumber.mapAlgHom (Algebra.ofId K C) (w i) * TrivSqZeroExt.inl (c i)).fst =
      ∑ i, (w i).fst • c i := by
  simp only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul, DualNumber.fst_mapAlgHom,
    TrivSqZeroExt.fst_inl, Algebra.ofId_apply, Algebra.smul_def]

private theorem boundedCoords_constant {C T : Type u} [CommRing C] [Algebra K C] [Fintype T]
    (c : T → C) (w : T → K) :
    TrivSqZeroExt.inl (∑ i, w i • c i) =
      ∑ i, DualNumber.mapAlgHom (Algebra.ofId K C) (TrivSqZeroExt.inl (w i)) *
        TrivSqZeroExt.inl (c i) := by
  apply TrivSqZeroExt.ext
  · simp only [TrivSqZeroExt.fst_inl, boundedCoords_fst]
  · simp only [TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_sum, DualNumber.snd_mul,
      DualNumber.fst_mapAlgHom, DualNumber.snd_mapAlgHom, TrivSqZeroExt.fst_inl, Algebra.ofId_apply,
      map_zero, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]

/-- Bounded marked derivations on the geometric curve charts detect all
forward and inverse coefficients of a dual-number isomorphism. -/
private theorem coordinates_eq_constant_of_boundedMarkedRealizations
    (ga : I → A') (gb : J → B')
    (p' : Marks → A' →ₐ[K] K) (q' : Marks → B' →ₐ[K] K)
    (ha : Function.Surjective (aeval ga : MvPolynomial I K →ₐ[K] A'))
    (hb : Function.Surjective (aeval gb : MvPolynomial J K →ₐ[K] B'))
    (hliA : LinearIndependent K ga) (hliB : LinearIndependent K gb)
    (hDerA : ∀ δ : Derivation K A' A',
      (∀ i, δ (ga i) ∈ Submodule.span K (Set.range ga)) →
        (∀ m z, p' m (δ z) = 0) → δ = 0)
    (hDerB : ∀ δ : Derivation K B' B',
      (∀ j, δ (gb j) ∈ Submodule.span K (Set.range gb)) →
        (∀ m z, q' m (δ z) = 0) → δ = 0)
    (x : MarkedIsomVariable I J → K) (y : MarkedIsomVariable I J → DualNumber K)
    (hred : ∀ v, (y v).fst = x v)
    (e : A' ≃ₐ[K] B')
    (eD : (DualNumber K ⊗[K] A') ≃ₐ[DualNumber K] (DualNumber K ⊗[K] B'))
    (heA : ∀ i, e (ga i) = ∑ j, x (.inl (i, j)) • gb j)
    (heB : ∀ j, e.symm (gb j) = ∑ i, x (.inr (j, i)) • ga i)
    (heDA : ∀ i, eD ((1 : DualNumber K) ⊗ₜ[K] ga i) =
      ∑ j, y (.inl (i, j)) • ((1 : DualNumber K) ⊗ₜ[K] gb j))
    (heDB : ∀ j, eD.symm ((1 : DualNumber K) ⊗ₜ[K] gb j) =
      ∑ i, y (.inr (j, i)) • ((1 : DualNumber K) ⊗ₜ[K] ga i))
    (heDMark : ∀ m, (dualMark (q' m)).comp eD.toAlgHom = dualMark (p' m)) :
    y = fun v => TrivSqZeroExt.inl (x v) := by
  let iA : A' →ₐ[K] DualNumber K ⊗[K] A' := Algebra.TensorProduct.includeRight
  let iB : B' →ₐ[K] DualNumber K ⊗[K] B' := Algebra.TensorProduct.includeRight
  let forward : A' →ₐ[K] DualNumber B' :=
    dualNumberBaseChange.comp
      (((AlgEquiv.toAlgHom (R := DualNumber K) eD).restrictScalars K).comp iA)
  let inverse : B' →ₐ[K] DualNumber A' :=
    dualNumberBaseChange.comp
      (((AlgEquiv.toAlgHom (R := DualNumber K) eD.symm).restrictScalars K).comp iB)
  have hForward (i : I) : forward (ga i) = ∑ j,
      DualNumber.mapAlgHom (Algebra.ofId K B') (y (.inl (i, j))) * TrivSqZeroExt.inl (gb j) := by
    change dualNumberBaseChange (eD ((1 : DualNumber K) ⊗ₜ[K] ga i)) = _
    rw [heDA, map_sum]
    exact Finset.sum_congr rfl fun j _ => dualNumberBaseChange_smul_base _ _
  have hInverse (j : J) : inverse (gb j) = ∑ i,
      DualNumber.mapAlgHom (Algebra.ofId K A') (y (.inr (j, i))) * TrivSqZeroExt.inl (ga i) := by
    change dualNumberBaseChange (eD.symm ((1 : DualNumber K) ⊗ₜ[K] gb j)) = _
    rw [heDB, map_sum]
    exact Finset.sum_congr rfl fun i _ => dualNumberBaseChange_smul_base _ _
  have hForwardRed : (TrivSqZeroExt.fstHom K B' B').comp forward = e.toAlgHom := by
    apply hom_eq_of_eq_on_affine_generators ga ha
    intro i
    change (forward (ga i)).fst = e (ga i)
    rw [hForward, boundedCoords_fst]
    simpa only [hred] using (heA i).symm
  have hInverseRed : (TrivSqZeroExt.fstHom K A' A').comp inverse = e.symm.toAlgHom := by
    apply hom_eq_of_eq_on_affine_generators gb hb
    intro j
    change (inverse (gb j)).fst = e.symm (gb j)
    rw [hInverse, boundedCoords_fst]
    simpa only [hred] using (heB j).symm
  have hForwardMark (m : Marks) : (DualNumber.mapAlgHom (q' m)).comp forward =
      (TrivSqZeroExt.inlAlgHom K K K).comp (p' m) := by
    apply AlgHom.ext
    intro z
    change DualNumber.mapAlgHom (q' m) (dualNumberBaseChange (eD (iA z))) =
      algebraMap K (DualNumber K) (p' m z)
    rw [dualMark_push]
    have hh : dualMark (q' m) (eD (iA z)) = dualMark (p' m) (iA z) :=
      DFunLike.congr_fun (heDMark m) (iA z)
    exact hh.trans (dualMark_on_base (p' m) z)
  have hInverseMark (m : Marks) : (DualNumber.mapAlgHom (p' m)).comp inverse =
      (TrivSqZeroExt.inlAlgHom K K K).comp (q' m) := by
    apply AlgHom.ext
    intro z
    change DualNumber.mapAlgHom (p' m) (dualNumberBaseChange (eD.symm (iB z))) =
      algebraMap K (DualNumber K) (q' m z)
    rw [dualMark_push]
    have hh := (DFunLike.congr_fun (heDMark m) (eD.symm (iB z))).symm
    change dualMark (p' m) (eD.symm (iB z)) = dualMark (q' m) (eD (eD.symm (iB z))) at hh
    rw [eD.apply_symm_apply] at hh
    exact hh.trans (dualMark_on_base (q' m) z)
  have hAConstant := boundedMarkedLift_eq_constant ga gb p' q' e forward hForwardRed
    (fun i => by
      rw [hForward]
      exact lift_snd_generator_mem gb) (fun j i => x (.inr (j, i)))
    (fun j => heB j) hForwardMark hDerB
  have hBConstant := boundedMarkedLift_eq_constant gb ga q' p' e.symm inverse hInverseRed
    (fun j => by
      rw [hInverse]
      exact lift_snd_generator_mem ga) (fun i j => x (.inl (i, j)))
    (fun i => heA i) hInverseMark hDerA
  funext v
  cases v with
  | inl ij =>
      obtain ⟨i, j⟩ := ij
      have hEq := (hForward i).symm.trans (DFunLike.congr_fun hAConstant (ga i))
      have hGen : TrivSqZeroExt.inl (e (ga i)) = ∑ j,
          DualNumber.mapAlgHom (Algebra.ofId K B') (TrivSqZeroExt.inl (x (.inl (i, j)))) *
            TrivSqZeroExt.inl (gb j) := by
        rw [show e (ga i) = ∑ j, x (.inl (i, j)) • gb j from heA i]
        exact boundedCoords_constant gb (fun j => x (.inl (i, j)))
      exact congrFun (DualNumber.coordinates_eq_of_sum_mul_inl_eq gb hliB (hEq.trans hGen)) j
  | inr ji =>
      obtain ⟨j, i⟩ := ji
      have hEq := (hInverse j).symm.trans (DFunLike.congr_fun hBConstant (gb j))
      have hGen : TrivSqZeroExt.inl (e.symm (gb j)) = ∑ i,
          DualNumber.mapAlgHom (Algebra.ofId K A') (TrivSqZeroExt.inl (x (.inr (j, i)))) *
            TrivSqZeroExt.inl (ga i) := by
        rw [show e.symm (gb j) = ∑ i, x (.inr (j, i)) • ga i from heB j]
        exact boundedCoords_constant ga (fun i => x (.inr (j, i)))
      exact congrFun (DualNumber.coordinates_eq_of_sum_mul_inl_eq ga hliA (hEq.trans hGen)) i

private structure AffineMarkedSpecializationData
    {R S C C' T L Marks : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing C']
    [Algebra R S] [Algebra R C] [Algebra R C'] [Algebra S C']
    (g : C →ₐ[R] C') (a : T → C) (rels : Finset (MvPolynomial T R))
    (p : Marks → C →ₐ[R] R) (p' : Marks → C' →ₐ[S] S) (elements : L → C) : Prop where
  surjective : Function.Surjective (aeval (g ∘ a) : MvPolynomial T S →ₐ[S] C')
  ker_eq : RingHom.ker (aeval (g ∘ a) : MvPolynomial T S →ₐ[S] C').toRingHom =
    Ideal.span (MvPolynomial.map (algebraMap R S) '' (↑rels : Set (MvPolynomial T R)))
  independent : LinearIndependent S (g ∘ elements)
  marks_eq : ∀ m z, p' m (g z) = algebraMap R S (p m z)

private theorem exists_markedRealization_of_chartData
    {R S A B A' B' I J Marks C₀ D₀ : Type u}
    [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [Algebra R S] [Algebra R A] [Algebra R B] [Algebra R A'] [Algebra R B']
    [Algebra S A'] [Algebra S B'] [IsScalarTower R S A'] [IsScalarTower R S B']
    [Fintype I] [Fintype J] [Fintype C₀] [Fintype D₀]
    (a : I → A) (b : J → B)
    (ra : Finset (MvPolynomial I R)) (rb : Finset (MvPolynomial J R))
    (p : Marks → A →ₐ[R] R) (q : Marks → B →ₐ[R] R)
    (coeffA : MarkedIsomEquationCoefficients (R := R) (C₀ := C₀)
      (markedIsomFirstAlgebraEquation a rb))
    (coeffB : MarkedIsomEquationCoefficients (R := R) (C₀ := D₀)
      (markedIsomSecondAlgebraEquation b ra))
    (gA : A →ₐ[R] A') (gB : B →ₐ[R] B')
    (p' : Marks → A' →ₐ[S] S) (q' : Marks → B' →ₐ[S] S)
    (hA : AffineMarkedSpecializationData gA a ra p p' coeffA.elements)
    (hB : AffineMarkedSpecializationData gB b rb q q' coeffB.elements)
    (x : MarkedIsomVariable I J → S)
    (hx : ∀ i, aeval x (markedIsomCoefficientEquation a b ra rb p q coeffA coeffB i) = 0) :
    ∃ e : A' ≃ₐ[S] B',
      (∀ i, e (gA (a i)) = ∑ j, x (.inl (i, j)) • gB (b j)) ∧
      (∀ j, e.symm (gB (b j)) = ∑ i, x (.inr (j, i)) • gA (a i)) ∧
      ∀ m, (q' m).comp e.toAlgHom = p' m :=
  (existsUnique_markedAlgEquiv_of_parameter_solution (S := S) (A' := A') (B' := B')
    a b ra rb p q coeffA coeffB gA gB hA.surjective hB.surjective hA.ker_eq hB.ker_eq p' q'
    hA.marks_eq hB.marks_eq hA.independent hB.independent x hx).exists

private def geometricDualChartMap {C C' : Type u} [CommRing C] [CommRing C']
    [Algebra R C] [Algebra R C'] [Algebra K C'] [IsScalarTower R K C']
    (g : C →ₐ[R] C') : C →ₐ[R] DualNumber K ⊗[K] C' :=
  ((Algebra.TensorProduct.includeRight (R := K) (A := DualNumber K) (B := C')).restrictScalars
    R).comp g

/-- The specified geometric chart supplies the presentation, independent
coefficient family and marked evaluations on its actual dual extension. -/
private theorem geometricDualChartMap_data
    {C C' T L : Type u} [CommRing C] [CommRing C']
    [Algebra R C] [Algebra R C'] [Algebra K C'] [IsScalarTower R K C']
    (g : C →ₐ[R] C') (a : T → C) (r : Finset (MvPolynomial T R))
    (p : Marks → C →ₐ[R] R) (p' : Marks → C' →ₐ[K] K) (elements : L → C)
    (ha : Function.Surjective (aeval (g ∘ a) : MvPolynomial T K →ₐ[K] C'))
    (hk : RingHom.ker (aeval (g ∘ a) : MvPolynomial T K →ₐ[K] C').toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap R K) '' (↑r : Set (MvPolynomial T R))))
    (hp : ∀ m z, p' m (g z) = algebraMap R K (p m z))
    (hli : LinearIndependent K (g ∘ elements)) :
    AffineMarkedSpecializationData (S := DualNumber K) (C' := DualNumber K ⊗[K] C')
      (geometricDualChartMap (K := K) g) a r p (fun m => dualMark (p' m)) elements := by
  obtain ⟨hSurj, hKer⟩ := affinePresentation_baseChange_geometricDualNumber a r g ha hk
  have hLiD : LinearIndependent (DualNumber K)
      (fun i => (1 : DualNumber K) ⊗ₜ[K] g (elements i)) :=
    Module.Flat.linearIndependent_one_tmul (R := K) (S := DualNumber K) (M := C') hli
  refine ⟨hSurj, hKer, hLiD, fun m z => ?_⟩
  change dualMark (p' m)
    (Algebra.TensorProduct.includeRight (R := K) (A := DualNumber K) (g z)) = _
  rw [dualMark_on_base, hp m z]
  exact (IsScalarTower.algebraMap_apply R K (DualNumber K) (p m z)).symm

/-- A solution of the integral equations in the geometric dual numbers is
realized on the two actual scalar-extended charts. -/
private theorem exists_geometricDualMarkedParameterRealization
    (a : I → A) (b : J → B)
    (ra : Finset (MvPolynomial I R)) (rb : Finset (MvPolynomial J R))
    (p : Marks → A →ₐ[R] R) (q : Marks → B →ₐ[R] R)
    (coeffA : MarkedIsomEquationCoefficients (R := R) (C₀ := C₀)
      (markedIsomFirstAlgebraEquation a rb))
    (coeffB : MarkedIsomEquationCoefficients (R := R) (C₀ := D₀)
      (markedIsomSecondAlgebraEquation b ra))
    (gA : A →ₐ[R] A') (gB : B →ₐ[R] B')
    (ha : Function.Surjective (aeval (gA ∘ a) : MvPolynomial I K →ₐ[K] A'))
    (hb : Function.Surjective (aeval (gB ∘ b) : MvPolynomial J K →ₐ[K] B'))
    (hka : RingHom.ker (aeval (gA ∘ a) : MvPolynomial I K →ₐ[K] A').toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap R K) '' (↑ra : Set (MvPolynomial I R))))
    (hkb : RingHom.ker (aeval (gB ∘ b) : MvPolynomial J K →ₐ[K] B').toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap R K) '' (↑rb : Set (MvPolynomial J R))))
    (p' : Marks → A' →ₐ[K] K) (q' : Marks → B' →ₐ[K] K)
    (hp : ∀ m z, p' m (gA z) = algebraMap R K (p m z))
    (hq : ∀ m z, q' m (gB z) = algebraMap R K (q m z))
    (hliCoeffsA : LinearIndependent K (gA ∘ coeffA.elements))
    (hliCoeffsB : LinearIndependent K (gB ∘ coeffB.elements))
    (y : MarkedIsomVariable I J → DualNumber K)
    (hy : ∀ i, aeval y (markedIsomCoefficientEquation a b ra rb p q coeffA coeffB i) = 0) :
    ∃ eD : (DualNumber K ⊗[K] A') ≃ₐ[DualNumber K] (DualNumber K ⊗[K] B'),
      (∀ i, eD ((1 : DualNumber K) ⊗ₜ[K] gA (a i)) =
        ∑ j, y (.inl (i, j)) • ((1 : DualNumber K) ⊗ₜ[K] gB (b j))) ∧
      (∀ j, eD.symm ((1 : DualNumber K) ⊗ₜ[K] gB (b j)) =
        ∑ i, y (.inr (j, i)) • ((1 : DualNumber K) ⊗ₜ[K] gA (a i))) ∧
      ∀ m, (dualMark (q' m)).comp eD.toAlgHom = dualMark (p' m) := by
  let S := DualNumber K
  let Aₛ := S ⊗[K] A'
  let Bₛ := S ⊗[K] B'
  let : CommRing S := inferInstanceAs (CommRing (DualNumber K))
  let : CommRing Aₛ := inferInstanceAs (CommRing (DualNumber K ⊗[K] A'))
  let : CommRing Bₛ := inferInstanceAs (CommRing (DualNumber K ⊗[K] B'))
  let : Algebra R S := inferInstanceAs (Algebra R (DualNumber K))
  let : Algebra R Aₛ := inferInstanceAs (Algebra R (DualNumber K ⊗[K] A'))
  let : Algebra R Bₛ := inferInstanceAs (Algebra R (DualNumber K ⊗[K] B'))
  let : Algebra S Aₛ := inferInstanceAs (Algebra (DualNumber K) (DualNumber K ⊗[K] A'))
  let : Algebra S Bₛ := inferInstanceAs (Algebra (DualNumber K) (DualNumber K ⊗[K] B'))
  let : IsScalarTower R S Aₛ :=
    inferInstanceAs (IsScalarTower R (DualNumber K) (DualNumber K ⊗[K] A'))
  let : IsScalarTower R S Bₛ :=
    inferInstanceAs (IsScalarTower R (DualNumber K) (DualNumber K ⊗[K] B'))
  let gAD : A →ₐ[R] Aₛ := geometricDualChartMap gA
  let gBD : B →ₐ[R] Bₛ := geometricDualChartMap gB
  let pD : Marks → Aₛ →ₐ[S] S := fun m => dualMark (p' m)
  let qD : Marks → Bₛ →ₐ[S] S := fun m => dualMark (q' m)
  have hAD : AffineMarkedSpecializationData (S := S) (C' := Aₛ) gAD a ra p pD coeffA.elements :=
    geometricDualChartMap_data gA a ra p p' coeffA.elements ha hka hp hliCoeffsA
  have hBD : AffineMarkedSpecializationData (S := S) (C' := Bₛ) gBD b rb q qD coeffB.elements :=
    geometricDualChartMap_data gB b rb q q' coeffB.elements hb hkb hq hliCoeffsB
  exact exists_markedRealization_of_chartData (S := S) (A' := Aₛ) (B' := Bₛ)
    a b ra rb p q coeffA coeffB gAD gBD pD qD hAD hBD y hy

/-- Over a geometric field, the unchanged integral parameter equations have
constant dual-number solutions whenever the corresponding bounded marked
derivations of both actual fiber charts vanish. -/
theorem boundedMarkedParameter_geometricSolution_eq_constant
    (a : I → A) (b : J → B)
    (ra : Finset (MvPolynomial I R)) (rb : Finset (MvPolynomial J R))
    (p : Marks → A →ₐ[R] R) (q : Marks → B →ₐ[R] R)
    (coeffA : MarkedIsomEquationCoefficients (R := R) (C₀ := C₀)
      (markedIsomFirstAlgebraEquation a rb))
    (coeffB : MarkedIsomEquationCoefficients (R := R) (C₀ := D₀)
      (markedIsomSecondAlgebraEquation b ra))
    (gA : A →ₐ[R] A') (gB : B →ₐ[R] B')
    (ha : Function.Surjective (aeval (gA ∘ a) : MvPolynomial I K →ₐ[K] A'))
    (hb : Function.Surjective (aeval (gB ∘ b) : MvPolynomial J K →ₐ[K] B'))
    (hka : RingHom.ker (aeval (gA ∘ a) : MvPolynomial I K →ₐ[K] A').toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap R K) '' (↑ra : Set (MvPolynomial I R))))
    (hkb : RingHom.ker (aeval (gB ∘ b) : MvPolynomial J K →ₐ[K] B').toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap R K) '' (↑rb : Set (MvPolynomial J R))))
    (p' : Marks → A' →ₐ[K] K) (q' : Marks → B' →ₐ[K] K)
    (hp : ∀ m z, p' m (gA z) = algebraMap R K (p m z))
    (hq : ∀ m z, q' m (gB z) = algebraMap R K (q m z))
    (hliA : LinearIndependent K (gA ∘ a)) (hliB : LinearIndependent K (gB ∘ b))
    (hliCoeffsA : LinearIndependent K (gA ∘ coeffA.elements))
    (hliCoeffsB : LinearIndependent K (gB ∘ coeffB.elements))
    (hDerA : ∀ δ : Derivation K A' A',
      (∀ i, δ (gA (a i)) ∈ Submodule.span K (Set.range (gA ∘ a))) →
        (∀ m z, p' m (δ z) = 0) → δ = 0)
    (hDerB : ∀ δ : Derivation K B' B',
      (∀ j, δ (gB (b j)) ∈ Submodule.span K (Set.range (gB ∘ b))) →
        (∀ m z, q' m (δ z) = 0) → δ = 0)
    (x : MarkedIsomVariable I J → K) (y : MarkedIsomVariable I J → DualNumber K)
    (hx : ∀ i, aeval x (markedIsomCoefficientEquation a b ra rb p q coeffA coeffB i) = 0)
    (hy : ∀ i, aeval y (markedIsomCoefficientEquation a b ra rb p q coeffA coeffB i) = 0)
    (hred : ∀ v, (y v).fst = x v) :
    y = fun v => TrivSqZeroExt.inl (x v) := by
  let ga := gA ∘ a
  let gb := gB ∘ b
  obtain ⟨e, ⟨heA, heB, _⟩, _⟩ :=
    existsUnique_markedAlgEquiv_of_parameter_solution (S := K) a b ra rb p q coeffA coeffB
      gA gB ha hb hka hkb p' q' hp hq hliCoeffsA hliCoeffsB x hx
  obtain ⟨eD, heDA, heDB, heDMark⟩ :=
    exists_geometricDualMarkedParameterRealization (K := K)
      a b ra rb p q coeffA coeffB gA gB ha hb hka hkb p' q' hp hq hliCoeffsA hliCoeffsB y hy
  exact coordinates_eq_constant_of_boundedMarkedRealizations (K := K) ga gb p' q' ha hb
    hliA hliB hDerA hDerB x y hred e eD heA heB heDA heDB heDMark

end GeometricParameterRigidity

end AnabelianGeometry.WeightFiltration
