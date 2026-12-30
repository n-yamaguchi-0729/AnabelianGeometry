/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.RootChartCoverBaseChange
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.PrimitiveScalingEqualizer
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.FlatEqualizerBaseChange
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.RootNormalizationDescent
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.StrictHenselianKummerInvariants
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.NormalDomainRoot
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleColimits.EqualizerAlgebra

/-! # The original normalization after strictly Henselian base change -/

public section

noncomputable section

open Polynomial
open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

/-- After a flat strictly Henselian base change, the original fixed algebra
of a root chart cover is a product of lower-degree root charts. -/
theorem exists_strictHenselianBaseChange_rootEqualizer_algEquiv_pi
    (R S E : Type u) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [HenselianLocalRing S] [IsIntegrallyClosed S] [IsSepClosed (IsLocalRing.ResidueField S)]
    [CommRing E] [Algebra R E] [Algebra R S] [Module.Flat R S] [FaithfulSMul R S]
    (a : R) (n : ℕ) (hn : 0 < n) (ζ : rootsOfUnity n R) (hζ : IsPrimitiveRoot (ζ.val : R) n)
    (hprime : Prime (algebraMap R S a)) (hmax : algebraMap R S a ∈ IsLocalRing.maximalIdeal S) :
    let D := AdjoinRoot (X ^ n - C a)
    ∀ [Algebra D E] [IsScalarTower R D E] [Module.Finite D E] [Algebra.Etale D E]
      (ρ : rootsOfUnity n R →* (E ≃ₐ[R] E))
      (_ : ∀ g d, ρ g (algebraMap D E d) = algebraMap D E (kummerRootScalingMulHom a n g d)),
      let σ := (ρ ζ).toAlgHom
      let F := AlgHom.equalizer σ (AlgHom.id R E)
      ∃ (I : Type u) (_ : Finite I) (m : I → ℕ), (∀ i, 0 < m i ∧ m i ∣ n) ∧
        Nonempty ((S ⊗[R] F) ≃ₐ[S] ((i : I) → AdjoinRoot (X ^ m i - C (algebraMap R S a)))) := by
  intro D hAlg hTower hFinite hEtale ρ hρ σ F
  let b := algebraMap R S a
  let D' := AdjoinRoot (X ^ n - C b)
  let : IsDomain D' := isDomain_adjoinRoot_X_pow_sub_C_of_prime hn _ hprime
  let : Algebra D D' := rootBaseChangeRootAlgebra R S n a
  let E' := D' ⊗[D] E
  let e : (S ⊗[R] E) ≃ₐ[S] E' :=
    @rootChartCoverBaseChangeAlgEquiv R S _ _ _ E _ _ a n hAlg hTower
  let i := rootOfUnityBaseChange R S n
  let iEquiv := MulEquiv.ofBijective i (rootOfUnityBaseChange_bijective R S hn ζ hζ)
  let η : rootsOfUnity n S := i ζ
  have hη : IsPrimitiveRoot (η.val : S) n :=
    hζ.map_of_injective (f := algebraMap R S) (FaithfulSMul.algebraMap_injective R S)
  have hiη : iEquiv.symm η = ζ := iEquiv.symm_apply_apply ζ
  let ρ' : rootsOfUnity n S →* (E' ≃ₐ[S] E') :=
    e.autCongr.toMonoidHom.comp ((tensorProductAlgebraAutBaseChange R S E).comp
      (ρ.comp iEquiv.symm.toMonoidHom))
  have hρ' (g : rootsOfUnity n S) (d : D') :
      ρ' g (algebraMap D' E' d) = algebraMap D' E' (kummerRootScalingMulHom b n g d) := by
    obtain ⟨g, rfl⟩ := iEquiv.surjective g
    have hg : iEquiv.symm (iEquiv g) = g := iEquiv.symm_apply_apply g
    have acted : ρ' (iEquiv g) = e.autCongr (tensorProductAlgebraAutBaseChange R S E (ρ g)) :=
      congrArg (fun h ↦ e.autCongr (tensorProductAlgebraAutBaseChange R S E (ρ h))) hg
    have hs : iEquiv g = i g := rfl
    have semilinear := @rootChartCoverBaseChange_semilinear R S _ _ _ E _ _ a n
      hAlg hTower g (ρ g) (hρ g) d
    rw [acted, hs]
    exact semilinear
  obtain ⟨I, hI, m, hm, ⟨f⟩⟩ :=
    exists_strictHenselianKummerInvariants_algEquiv_pi S E' b hmax n hn ρ' hρ'
  obtain ⟨f₁, _⟩ := exists_flatBaseChange_equalizerAlgEquiv R S E E σ (AlgHom.id R E)
  let σS := Algebra.TensorProduct.map (AlgHom.id S S) σ
  have idS : Algebra.TensorProduct.map (AlgHom.id S S) (AlgHom.id R E) =
      AlgHom.id S (S ⊗[R] E) := Algebra.TensorProduct.map_id
  have hσS : e.toAlgHom.comp σS = (ρ' η).toAlgHom.comp e.toAlgHom := by
    apply AlgHom.ext
    intro x
    change e (tensorProductAlgebraAutBaseChange R S E (ρ ζ) x) =
      e (tensorProductAlgebraAutBaseChange R S E (ρ (iEquiv.symm η)) (e.symm (e x)))
    rw [hiη]
    exact congrArg (fun z ↦ e (tensorProductAlgebraAutBaseChange R S E (ρ ζ) z))
      (e.symm_apply_apply x).symm
  have hconj : e.toAlgHom.comp (σS.comp e.symm.toAlgHom) = (ρ' η).toAlgHom := by
    ext x
    exact (DFunLike.congr_fun hσS (e.symm x)).trans
      (congrArg (ρ' η) (e.apply_symm_apply x))
  have hid : e.toAlgHom.comp ((Algebra.TensorProduct.map (AlgHom.id S S)
      (AlgHom.id R E)).comp e.symm.toAlgHom) = AlgHom.id S E' := by
    rw [idS]
    ext x
    exact e.apply_symm_apply x
  have hEq := Stacks.FundamentalGroup.map_equalizer_eq e e σS
    (Algebra.TensorProduct.map (AlgHom.id S S) (AlgHom.id R E))
  rw [hconj, hid] at hEq
  let f₂ := (e.subalgebraMap _).trans (Subalgebra.equivOfEq _ _ hEq)
  let F' := ⨅ g : rootsOfUnity n S, AlgHom.equalizer (ρ' g).toAlgHom (AlgHom.id S E')
  let f₃ := Subalgebra.equivOfEq _ F' (rootScalingInvariants_eq_equalizer hn η hη ρ').symm
  exact ⟨I, hI, m, hm, ⟨((f₁.trans f₂).trans f₃).trans f⟩⟩

/-- The original normalization at a flat strictly Henselian boundary chart
is the product of lower-degree roots of the original coordinate. -/
theorem exists_strictHenselianBaseChange_integralClosure_algEquiv_pi
    (R S L : Type u) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [HenselianLocalRing S] [IsIntegrallyClosed S] [IsSepClosed (IsLocalRing.ResidueField S)]
    [CommRing L] [IsDomain L] [Algebra R L] [FaithfulSMul R L]
    [Algebra R S] [Module.Flat R S] [FaithfulSMul R S]
    (a : R) (n : ℕ) (hn : 0 < n) (ζ : rootsOfUnity n R) (hζ : IsPrimitiveRoot (ζ.val : R) n)
    (hprime : Prime (algebraMap R S a)) (hmax : algebraMap R S a ∈ IsLocalRing.maximalIdeal S) :
    let D := AdjoinRoot (X ^ n - C a)
    let T := AdjoinRoot (X ^ n - C (algebraMap R L a))
    let : Algebra D T := rootBaseChangeRootAlgebra R L n a
    let : IsScalarTower R D T := IsScalarTower.of_algebraMap_eq
      (fun r ↦ (rootBaseChangeRootAlgebra_base R L n a r).symm)
    let E := integralClosure D T
    ∀ [Module.Finite D E] [Algebra.Etale D E],
      ∃ (I : Type u) (_ : Finite I) (m : I → ℕ), (∀ i, 0 < m i ∧ m i ∣ n) ∧
        Nonempty ((S ⊗[R] integralClosure R L) ≃ₐ[S]
          ((i : I) → AdjoinRoot (X ^ m i - C (algebraMap R S a)))) := by
  intro D T hAlg hTower E hFinite hEtale
  let hETower : IsScalarTower R D E := IsScalarTower.of_algebraMap_eq
    fun r ↦ Subtype.ext (IsScalarTower.algebraMap_apply R D T r)
  let ρ := rootNormalizationScalingMulHom R L a n
  have hρ (g : rootsOfUnity n R) (d : D) :
      ρ g (algebraMap D E d) = algebraMap D E (kummerRootScalingMulHom a n g d) :=
    rootNormalizationScalingMulHom_algebraMap R L a n g d
  obtain ⟨I, hI, m, hm, ⟨f⟩⟩ :=
    @exists_strictHenselianBaseChange_rootEqualizer_algEquiv_pi R S E
      _ _ _ _ _ _ _ _ _ _ _ _ a n hn ζ hζ hprime hmax _ hETower hFinite hEtale ρ hρ
  obtain ⟨e, _⟩ := exists_integralClosureAlgEquiv_rootNormalization_fixed R L a n hn ζ hζ
  exact ⟨I, hI, m, hm, ⟨(Algebra.TensorProduct.congr AlgEquiv.refl e).trans f⟩⟩

end EtaleFundamentalGroups.Kummer
