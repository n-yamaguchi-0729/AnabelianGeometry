/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitAffineParametersAtPlace
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitAffineParameterCoefficientModels
public import Nyll.GaloisCohomology.FieldTheory.NumberFieldFiniteGeneration

/-! # Lifting the original parameters at a common place -/

public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- A lift of a point of the actual scalar extension restricts to a lift
of the original parameter point, with its literal original coefficient map. -/
theorem exists_originalParameterPointLift_of_tensorPointLift
    {R S D A κ : Type} [CommRing R] [CommRing S] [CommRing D] [CommRing A] [Field κ]
    [Algebra R S] [Algebra R D] (f : S →+* A) (ρ : A →+* κ) (u : D →+* κ)
    (hBase : u.comp (algebraMap R D) = (ρ.comp f).comp (algebraMap R S))
    (hLift : ∀ w : S ⊗[R] D →+* κ, w.comp (algebraMap S (S ⊗[R] D)) = ρ.comp f →
      ∃ z : S ⊗[R] D →+* A, z.comp (algebraMap S (S ⊗[R] D)) = f ∧ ρ.comp z = w) :
    ∃ z : D →+* A, z.comp (algebraMap R D) = f.comp (algebraMap R S) ∧ ρ.comp z = u := by
  let : Algebra R κ := ((ρ.comp f).comp (algebraMap R S)).toAlgebra
  let v : S →ₐ[R] κ :=
    { toRingHom := ρ.comp f, commutes' := fun _ => rfl }
  let u₀ : D →ₐ[R] κ :=
    { toRingHom := u, commutes' := RingHom.congr_fun hBase }
  let w := Algebra.TensorProduct.lift v u₀ (fun _ _ => Commute.all _ _)
  have hw : w.toRingHom.comp (algebraMap S (S ⊗[R] D)) = ρ.comp f := by
    apply RingHom.ext
    intro b
    change w (b ⊗ₜ[R] (1 : D)) = v b
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  obtain ⟨t, ht, htρ⟩ := hLift w.toRingHom hw
  let a : D →ₐ[R] S ⊗[R] D := Algebra.TensorProduct.includeRight
  refine ⟨t.comp a.toRingHom, ?_, ?_⟩
  · apply RingHom.ext
    intro b
    change t (a (algebraMap R D b)) = f (algebraMap R S b)
    rw [a.commutes, IsScalarTower.algebraMap_apply R S (S ⊗[R] D)]
    exact RingHom.congr_fun ht (algebraMap R S b)
  · apply RingHom.ext
    intro b
    have h := RingHom.congr_fun htρ ((1 : S) ⊗ₜ[R] b)
    change ρ (t ((1 : S) ⊗ₜ[R] b)) = w ((1 : S) ⊗ₜ[R] b) at h
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul] at h
    exact h

/-- The point-lifting condition at the chosen common coefficient map gives
sections of the marked equations over their own coefficient ring. -/
theorem parameterSections_of_commonCoefficientPointLifts
    {R T D A κ : Type} [CommRing R] [CommRing T] [CommRing D] [CommRing A] [Field κ]
    [Algebra R T] [Algebra R D] [Algebra T A] [Algebra A κ]
    [Algebra R A] [Algebra R κ] [IsScalarTower R T A] [IsScalarTower R A κ]
    (hLift : ∀ w : T ⊗[R] D →+* κ,
      w.comp (algebraMap T (T ⊗[R] D)) = (algebraMap A κ).comp (algebraMap T A) →
      ∃ z : T ⊗[R] D →+* A, z.comp (algebraMap T (T ⊗[R] D)) = algebraMap T A ∧
        (algebraMap A κ).comp z = w)
    (v : D →ₐ[R] κ) :
    ∃ u : D →ₐ[R] A, ((Algebra.ofId A κ).restrictScalars R).comp u = v := by
  let f : T →+* A := algebraMap T A
  let ρ : A →+* κ := algebraMap A κ
  have hBase : v.toRingHom.comp (algebraMap R D) = (ρ.comp f).comp (algebraMap R T) := by
    apply RingHom.ext
    intro r
    change v (algebraMap R D r) = ρ (f (algebraMap R T r))
    rw [v.commutes, ← IsScalarTower.algebraMap_apply R T A,
      ← IsScalarTower.algebraMap_apply R A κ]
  obtain ⟨z, hz, hRes⟩ :=
    exists_originalParameterPointLift_of_tensorPointLift f ρ v.toRingHom hBase hLift
  let u : D →ₐ[R] A :=
    { toRingHom := z
      commutes' := fun r => (RingHom.congr_fun hz r).trans
        (IsScalarTower.algebraMap_apply R T A r).symm }
  exact ⟨u, AlgHom.toRingHom_injective hRes⟩

private theorem exists_degreeOne_place_lifting_originalAffineParameters
    {T L : Type} [CommRing T] [Field L] [NumberField L]
    (S : Subalgebra ℤ L) (hS : S.FG) [IsFractionRing S L]
    {I : Type} [Finite I] (D : I → Type) [∀ i, CommRing (D i)] [∀ i, Algebra T (D i)]
    (ψ : T →+* S) (hψ : Function.Injective ψ)
    (hFamily : let : Algebra T S := ψ.toAlgebra
      ∀ i, Algebra.FiniteType S (S ⊗[T] (D i)) ∧
        Algebra.IsFiniteSplit L (L ⊗[S] (S ⊗[T] (D i))))
    (S₀ : Finset T) (hS₀ : ∀ a ∈ S₀, a ≠ 0) (bad : Finset ℕ) :
    ∃ (p : ℕ), p.Prime ∧ p ∉ bad ∧ ∃ v : HeightOneSpectrum (𝓞 L),
      v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) ∧
      v.asIdeal.inertiaDeg ℤ = 1 ∧ Algebra.IsUnramifiedAt ℤ v.asIdeal ∧
      let A := (v.valuation L).valuationSubring
      ∃ f : T →+* A,
        A.subtype.comp f = (algebraMap S L).comp ψ ∧
        (∀ a ∈ S₀, IsUnit (f a)) ∧
        ∀ (i : I) (κ : Type) [Field κ] (ρ : A →+* κ) (u : D i →+* κ),
          u.comp (algebraMap T (D i)) = ρ.comp f →
          ∃ z : D i →+* A, z.comp (algebraMap T (D i)) = f ∧ ρ.comp z = u := by
  classical
  let : Algebra T S := ψ.toAlgebra
  let B (i : I) := S ⊗[T] (D i)
  let : ∀ i, CommRing (B i) := fun i => inferInstanceAs (CommRing (S ⊗[T] (D i)))
  let : ∀ i, Algebra S (B i) := fun i => inferInstanceAs (Algebra S (S ⊗[T] (D i)))
  let : ∀ i, Algebra.FiniteType S (B i) := fun i => (hFamily i).1
  let : ∀ i, Algebra.IsFiniteSplit L (L ⊗[S] (B i)) := fun i => (hFamily i).2
  let S₁ := S₀.image ψ
  have hS₁ : ∀ a ∈ S₁, a ≠ 0 := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    intro h
    exact hS₀ b hb (hψ (h.trans ψ.map_zero.symm))
  obtain ⟨p, hp, hpBad, v, hv, hDeg, hRam, f, hf, hu, hLifts⟩ :=
    exists_degreeOne_place_lifting_splitAffineParameters L S hS B S₁ hS₁ bad
  let A := (v.valuation L).valuationSubring
  let g := f.comp ψ
  have hg : A.subtype.comp g = (algebraMap S L).comp ψ := by
    exact (RingHom.comp_assoc ψ f A.subtype).symm.trans
      (congrArg (fun h : S →+* L => h.comp ψ) hf)
  refine ⟨p, hp, hpBad, v, hv, hDeg, hRam, g, hg, ?_, ?_⟩
  · intro a ha
    exact hu (ψ a) (Finset.mem_image_of_mem ψ ha)
  · intro i κ _ ρ u hBase
    have hBase' : u.comp (algebraMap T (D i)) = (ρ.comp f).comp (algebraMap T S) :=
      hBase.trans (RingHom.comp_assoc ψ f ρ).symm
    exact exists_originalParameterPointLift_of_tensorPointLift f ρ u hBase' (hLifts i κ ρ)


/-- The same Galois splitting field and degree-one place account for residue
points of every original finite étale generic parameter algebra. -/
theorem exists_finiteGalois_degreeOne_place_lifting_affineParameters
    (k Ω : Type) [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    [IsSepClosure k Ω] [IsAlgClosed Ω] (E : FiniteGaloisIntermediateField k Ω)
    (T : Subalgebra ℤ E) (hT : T.FG)
    {I : Type} [Finite I] (D : I → Type) [∀ i, CommRing (D i)] [∀ i, Algebra T (D i)]
    [∀ i, Algebra.FiniteType T (D i)]
    [∀ i, Module.Finite E (E ⊗[T] (D i))] [∀ i, Algebra.Etale E (E ⊗[T] (D i))]
    (S₀ : Finset T) (hS₀ : ∀ a ∈ S₀, a ≠ 0) (bad : Finset ℕ) :
    ∃ (F : FiniteGaloisIntermediateField k Ω) (hEF : E ≤ F),
      let L := IntermediateField.extendScalars ((FiniteGaloisIntermediateField.le_iff E F).mp hEF)
      let : Module.Finite k L := F.finiteDimensional
      let : NumberField L := NumberField.of_module_finite k L
      ∃ (p : ℕ), p.Prime ∧ p ∉ bad ∧ ∃ v : HeightOneSpectrum (𝓞 L),
        v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) ∧
        v.asIdeal.inertiaDeg ℤ = 1 ∧ Algebra.IsUnramifiedAt ℤ v.asIdeal ∧
        let A := (v.valuation L).valuationSubring
        ∃ f : T →+* A,
          A.subtype.comp f = (algebraMap E L).comp T.val.toRingHom ∧
          (∀ a ∈ S₀, IsUnit (f a)) ∧
          ∀ (i : I) (κ : Type) [Field κ] (ρ : A →+* κ) (u : D i →+* κ),
            u.comp (algebraMap T (D i)) = ρ.comp f →
            ∃ z : D i →+* A, z.comp (algebraMap T (D i)) = f ∧ ρ.comp z = u := by
  classical
  let : Algebra.FiniteType ℤ T := T.fg_iff_finiteType.mp hT
  obtain ⟨F, hEF, S, hS, hFrac, ψ, hψ, hFamily⟩ :=
    exists_finiteGalois_splitAffineParameter_coefficientModels k Ω E (T := ↥T) D
  let L := IntermediateField.extendScalars ((FiniteGaloisIntermediateField.le_iff E F).mp hEF)
  let : Module.Finite k L := F.finiteDimensional
  let : NumberField L := NumberField.of_module_finite k L
  let : IsFractionRing S L := hFrac
  have hInject : Function.Injective ψ := by
    intro a b hab
    apply Subtype.ext
    apply (algebraMap E L).injective
    have hEq := congrArg (algebraMap S L) hab
    exact (RingHom.congr_fun hψ a).symm.trans (hEq.trans (RingHom.congr_fun hψ b))
  obtain ⟨p, hp, hpBad, v, hv, hDeg, hRam, f, hf, hu, hLifts⟩ :=
    exists_degreeOne_place_lifting_originalAffineParameters S hS D ψ hInject hFamily S₀ hS₀ bad
  exact ⟨F, hEF, p, hp, hpBad, v, hv, hDeg, hRam, f, hf.trans hψ, hu, hLifts⟩

private theorem exists_primeValuation_lifting_originalAffineParameters
    {T L : Type} [CommRing T] [Field L] [CharZero L]
    (S : Subalgebra ℤ L) (hS : S.FG) [IsFractionRing S L]
    {I : Type} [Finite I] (D : I → Type) [∀ i, CommRing (D i)] [∀ i, Algebra T (D i)]
    (ψ : T →+* S)
    (hFamily : let : Algebra T S := ψ.toAlgebra
      ∀ i, Algebra.FiniteType S (S ⊗[T] (D i)) ∧
        Algebra.IsFiniteSplit L (L ⊗[S] (S ⊗[T] (D i))))
    (bad : Finset ℕ) :
    ∃ (p : ℕ), p.Prime ∧ p ∉ bad ∧ ∃ v : Valuation L (WithZero (Multiplicative ℤ)),
      v.IsRankOneDiscrete ∧ Nonempty (IsLocalRing.ResidueField v.valuationSubring ≃+* ZMod p) ∧
      ∃ f : T →+* v.valuationSubring,
        v.valuationSubring.subtype.comp f = (algebraMap S L).comp ψ ∧
        ∀ (i : I) (κ : Type) [Field κ] (ρ : v.valuationSubring →+* κ) (u : D i →+* κ),
          u.comp (algebraMap T (D i)) = ρ.comp f →
          ∃ z : D i →+* v.valuationSubring, z.comp (algebraMap T (D i)) = f ∧ ρ.comp z = u := by
  let : Algebra T S := ψ.toAlgebra
  let B (i : I) := S ⊗[T] (D i)
  let : ∀ i, CommRing (B i) := fun i => inferInstanceAs (CommRing (S ⊗[T] (D i)))
  let : ∀ i, Algebra S (B i) := fun i => inferInstanceAs (Algebra S (S ⊗[T] (D i)))
  let : ∀ i, Algebra.FiniteType S (B i) := fun i => (hFamily i).1
  let : ∀ i, Algebra.IsFiniteSplit L (L ⊗[S] (B i)) := fun i => (hFamily i).2
  obtain ⟨p, hp, hpBad, v, hv, hResidue, f, hf, hLifts⟩ :=
    exists_primeResidueValuation_lifting_splitAffineParameters L S hS B bad
  let g : T →+* v.valuationSubring := f.comp ψ
  have hg : v.valuationSubring.subtype.comp g = (algebraMap S L).comp ψ :=
    (RingHom.comp_assoc ψ f v.valuationSubring.subtype).symm.trans
      (congrArg (fun h : S →+* L => h.comp ψ) hf)
  refine ⟨p, hp, hpBad, v, hv, hResidue, g, hg, ?_⟩
  intro i κ _ ρ u hBase
  have hBase' : u.comp (algebraMap T (D i)) = (ρ.comp f).comp (algebraMap T S) :=
    hBase.trans (RingHom.comp_assoc ψ f ρ).symm
  exact exists_originalParameterPointLift_of_tensorPointLift f ρ u hBase' (hLifts i κ ρ)

/-- Each original parameter point lifts at the same prime-residue valuation
of a finite Galois splitting field. The lifts use the original coefficient map. -/
theorem exists_finiteGalois_primeValuation_lifting_affineParameters
    (k Ω : Type) [Field k] [CharZero k] [Field.FG k] [Field Ω] [Algebra k Ω]
    [IsSepClosure k Ω] [IsAlgClosed Ω] (E : FiniteGaloisIntermediateField k Ω)
    (T : Subalgebra ℤ E) (hT : T.FG)
    {I : Type} [Finite I] (D : I → Type) [∀ i, CommRing (D i)] [∀ i, Algebra T (D i)]
    [∀ i, Algebra.FiniteType T (D i)]
    [∀ i, Module.Finite E (E ⊗[T] (D i))] [∀ i, Algebra.Etale E (E ⊗[T] (D i))]
    (bad : Finset ℕ) :
    ∃ (F : FiniteGaloisIntermediateField k Ω) (hEF : E ≤ F),
      let L := IntermediateField.extendScalars ((FiniteGaloisIntermediateField.le_iff E F).mp hEF)
      ∃ (p : ℕ), p.Prime ∧ p ∉ bad ∧ ∃ v : Valuation L (WithZero (Multiplicative ℤ)),
        v.IsRankOneDiscrete ∧ Nonempty (IsLocalRing.ResidueField v.valuationSubring ≃+* ZMod p) ∧
        ∃ f : T →+* v.valuationSubring,
          v.valuationSubring.subtype.comp f = (algebraMap E L).comp T.val.toRingHom ∧
          ∀ (i : I) (κ : Type) [Field κ] (ρ : v.valuationSubring →+* κ) (u : D i →+* κ),
            u.comp (algebraMap T (D i)) = ρ.comp f →
            ∃ z : D i →+* v.valuationSubring,
              z.comp (algebraMap T (D i)) = f ∧ ρ.comp z = u := by
  let : Algebra.FiniteType ℤ T := T.fg_iff_finiteType.mp hT
  obtain ⟨F, hEF, S, hS, hFrac, ψ, hψ, hFamily⟩ :=
    exists_finiteGalois_splitAffineParameter_coefficientModels k Ω E (T := ↥T) D
  let L := IntermediateField.extendScalars ((FiniteGaloisIntermediateField.le_iff E F).mp hEF)
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let : IsFractionRing S L := hFrac
  obtain ⟨p, hp, hpBad, v, hv, hResidue, f, hf, hLifts⟩ :=
    exists_primeValuation_lifting_originalAffineParameters S hS D ψ hFamily bad
  exact ⟨F, hEF, p, hp, hpBad, v, hv, hResidue, f, hf.trans hψ, hLifts⟩

end AnabelianGeometry.WeightFiltration
