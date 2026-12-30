/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.RootNormalizationAction
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Recovering the original normalization as the fixed algebra -/

public section

noncomputable section

open Polynomial JacobianVarieties.Kummer

namespace EtaleFundamentalGroups.Kummer

universe u

/-- The original normalization maps isomorphically into the subalgebra of
the root normalization fixed by primitive scaling. The inclusion is the
original coefficient map on every element. -/
theorem exists_integralClosureAlgEquiv_rootNormalization_fixed
    (R L : Type u) [CommRing R] [CommRing L] [IsDomain L]
    [Algebra R L] [FaithfulSMul R L]
    (a : R) (n : ℕ) (hn : 0 < n) (ζ : rootsOfUnity n R) (hζ : IsPrimitiveRoot (ζ.val : R) n) :
    let D := AdjoinRoot (X ^ n - C a)
    let T := AdjoinRoot (X ^ n - C (algebraMap R L a))
    let : Algebra D T := rootBaseChangeRootAlgebra R L n a
    let : IsScalarTower R D T := IsScalarTower.of_algebraMap_eq
      (fun r ↦ (rootBaseChangeRootAlgebra_base R L n a r).symm)
    let S := (integralClosure D T).restrictScalars R
    let σ := rootNormalizationScaleHom R L a n ζ
    ∃ e : (integralClosure R L) ≃ₐ[R] AlgHom.equalizer σ (AlgHom.id R S),
      ∀ x : integralClosure R L, ((e x : S) : T) = algebraMap L T (x : L) := by
  intro D T aDT hRDT S σ
  let i := IsScalarTower.toAlgHom R L T
  let b := algebraMap R L a
  let η := rootOfUnityBaseChange R L n ζ
  have hη : IsPrimitiveRoot (η.val : L) n :=
    hζ.map_of_injective (f := algebraMap R L) (FaithfulSMul.algebraMap_injective R L)
  let f : integralClosure R L →ₐ[R] S :=
    (i.comp (integralClosure R L).val).codRestrict S fun x ↦
      (x.property.map i).tower_top
  let : Module.FaithfullyFlat L T := faithfullyFlat_adjoinRoot_X_pow_sub_C hn b
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact FaithfulSMul.algebraMap_injective L T (congrArg (fun z : S ↦ (z : T)) hxy)
  have hAmbient : (integralClosure R L).map i =
      S ⊓ AlgHom.equalizer ((kummerRootScale n b η).restrictScalars R) (AlgHom.id R T) :=
    integralClosure_map_eq_rootNormalization_fixed R L a n hn η hη
  have hRange : f.range = AlgHom.equalizer σ (AlgHom.id R S) := by
    ext x
    change (∃ y : integralClosure R L, f y = x) ↔ σ x = x
    constructor
    · rintro ⟨y, rfl⟩
      apply Subtype.ext
      exact (kummerRootScale n b η).commutes (y : L)
    · intro hfix
      have hx : (x : T) ∈ (integralClosure R L).map i := by
        rw [hAmbient]
        exact ⟨x.property, congrArg (fun z : S ↦ (z : T)) hfix⟩
      rcases Subalgebra.mem_map.mp hx with ⟨y, hy, hxy⟩
      exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩
  exact ⟨(AlgEquiv.ofInjective f hf).trans (Subalgebra.equivOfEq _ _ hRange), fun _ ↦ rfl⟩

/-- The same coefficient inclusion identifies the original normalization
with the invariants of the full group of root scalings. -/
theorem exists_integralClosureAlgEquiv_rootNormalization_invariants
    (R L : Type u) [CommRing R] [CommRing L] [IsDomain L]
    [Algebra R L] [FaithfulSMul R L]
    (a : R) (n : ℕ) (hn : 0 < n) (ζ : rootsOfUnity n R) (hζ : IsPrimitiveRoot (ζ.val : R) n) :
    let D := AdjoinRoot (X ^ n - C a)
    let T := AdjoinRoot (X ^ n - C (algebraMap R L a))
    let : Algebra D T := rootBaseChangeRootAlgebra R L n a
    let : IsScalarTower R D T := IsScalarTower.of_algebraMap_eq
      (fun r ↦ (rootBaseChangeRootAlgebra_base R L n a r).symm)
    let S := (integralClosure D T).restrictScalars R
    let ρ := rootNormalizationScalingMulHom R L a n
    let J := ⨅ g : rootsOfUnity n R, AlgHom.equalizer (ρ g).toAlgHom (AlgHom.id R S)
    ∃ e : (integralClosure R L) ≃ₐ[R] J,
      ∀ x : integralClosure R L, ((e x : S) : T) = algebraMap L T (x : L) := by
  intro D T aDT hRDT S ρ J
  let σ := rootNormalizationScaleHom R L a n ζ
  let Q := AlgHom.equalizer σ (AlgHom.id R S)
  obtain ⟨e, he⟩ := exists_integralClosureAlgEquiv_rootNormalization_fixed R L a n hn ζ hζ
  have hJ : J = Q := by
    ext x
    change (x ∈ ⨅ g : rootsOfUnity n R, AlgHom.equalizer (ρ g).toAlgHom (AlgHom.id R S)) ↔ x ∈ Q
    rw [Algebra.mem_iInf]
    constructor
    · intro hx
      exact hx ζ
    · intro hx g
      obtain ⟨v, hv⟩ := e.surjective (⟨x, hx⟩ : Q)
      have hc : (x : T) = algebraMap L T (v : L) :=
        (congrArg (fun z : Q ↦ ((z : S) : T)) hv).symm.trans (he v)
      change ρ g x = x
      apply Subtype.ext
      change kummerRootScale n (algebraMap R L a) (rootOfUnityBaseChange R L n g) (x : T) = (x : T)
      rw [hc]
      exact (kummerRootScale n (algebraMap R L a) (rootOfUnityBaseChange R L n g)).commutes (v : L)
  exact ⟨e.trans (Subalgebra.equivOfEq Q J hJ.symm), he⟩

end EtaleFundamentalGroups.Kummer
