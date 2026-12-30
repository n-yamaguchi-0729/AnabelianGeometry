/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Reduction.ValuationSpecialization
public import Nyll.AbelianVarieties.Tate.AlgebraicPoints
public import Mathlib.LinearAlgebra.FreeModule.PID

/-! # A functional criterion for the torsion-free inertia specialization -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NeronModelInfra

private theorem injective_of_linear_functional_factorization
    {S A B : Type*} [CommRing S] [AddCommGroup A] [AddCommGroup B]
    [Module S A] [Module S B] [Module.Free S A] (s : A →ₗ[S] B)
    (h : ∀ φ : A →ₗ[S] S, ∃ ψ : B →ₗ[S] S, ψ.comp s = φ) :
    Function.Injective s := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  let b := Module.Free.chooseBasis S A
  apply b.forall_coord_eq_zero_iff.mp
  intro i
  obtain ⟨ψ, hψ⟩ := h (b.coord i)
  exact (LinearMap.congr_fun hψ x).symm.trans
    ((congrArg ψ hx).trans ψ.map_zero)

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

variable {R Ω : Type u} [CommRing R] [Field Ω]
  (V : ValuationSubring Ω) [Algebra R V] [Algebra R Ω] [IsScalarTower R V Ω]
  [Algebra R (IsLocalRing.ResidueField V)] [IsScalarTower R V (IsLocalRing.ResidueField V)]
  {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} [IsProper f]
  (L : RelativeGroupLaw R f) (hc : L.IsCommutative)
  (K : Type u) [Field K] [Algebra R K] [Algebra K Ω] [IsScalarTower R K Ω]
  (p : ℕ) [Fact p.Prime]

/-- Factoring all invariant integral linear functionals through the actual
Tate specialization suffices for the comparison on torsion-free coinvariants. -/
theorem valuationInertiaTorsionFreeSpecialization_bijective_of_invariantDualFactorization
    [IsNoetherianRing R] [IsAlgClosed Ω] [CharZero Ω]
    (hA : AbelianSchemePropertyBundle R f)
    (hfactor : ∀ F : TateModule p (L.AlgPoints hc Ω) →ₗ[ℤ_[p]] ℤ_[p],
      (∀ d : V.inertiaSubgroup K,
        F.comp (valuationInertiaTateRepresentation V L hc K p d) = F) →
      ∃ G : TateModule p (L.AlgPoints hc (IsLocalRing.ResidueField V)) →ₗ[ℤ_[p]] ℤ_[p],
        G.comp (valuationTateSpecialization V L hc p) = F) :
    Function.Bijective (valuationInertiaTorsionFreeSpecialization V L hc K p) := by
  let ι := Spec.map (CommRingCat.ofHom (algebraMap R Ω))
  let LΩ := L.baseChange ι
  have hcΩ : LΩ.IsCommutative := IsCommutative.baseChange ι hc
  have hAΩ : AbelianSchemePropertyBundle Ω (baseChangeStr ι f) := hA.baseChange_of_field ι
  have : Smooth (baseChangeStr ι f) := hAΩ.smooth
  obtain ⟨g, hdim⟩ := LΩ.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  have : SmoothOfRelativeDimension g (baseChangeStr ι f) := hdim
  have hp : (p : Ω) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨b⟩ := LΩ.nonempty_basis_primePowerTateModule hcΩ hAΩ g p hp
  let e : LΩ.AlgPoints hcΩ Ω ≃+ L.AlgPoints hc Ω :=
    algPointsBaseChangeEquiv L hc LΩ hcΩ (fun _ _ _ => rfl)
  have : Module.Finite ℤ_[p] (TateModule p (L.AlgPoints hc Ω)) :=
    Module.Finite.of_basis (b.map (TateModule.congr p e))
  let ρ := valuationInertiaTateRepresentation V L hc K p
  let A := ρ.Coinvariants ⧸ Submodule.torsion ℤ_[p] ρ.Coinvariants
  let q : TateModule p (L.AlgPoints hc Ω) →ₗ[ℤ_[p]] A :=
    (Submodule.mkQ (Submodule.torsion ℤ_[p] ρ.Coinvariants)).comp
      (Representation.Coinvariants.mk ρ)
  have : Module.Finite ℤ_[p] A :=
    Module.Finite.of_surjective q
      ((Submodule.mkQ_surjective _).comp (Representation.Coinvariants.mk_surjective ρ))
  have : Module.Free ℤ_[p] A :=
    Module.free_of_finite_type_torsion_free'
  let s := valuationInertiaTorsionFreeSpecialization V L hc K p
  change Function.Bijective s
  refine ⟨injective_of_linear_functional_factorization s ?_,
    valuationInertiaTorsionFreeSpecialization_surjective V L hc K p hA⟩
  intro φ
  let F := φ.comp q
  have hF (d : V.inertiaSubgroup K) : F.comp (ρ d) = F := by
    apply LinearMap.ext
    intro x
    exact congrArg
      (fun z => φ (Submodule.mkQ (Submodule.torsion ℤ_[p] ρ.Coinvariants) z))
      (Representation.Coinvariants.mk_self_apply ρ d x)
  obtain ⟨G, hG⟩ := hfactor F hF
  obtain ⟨_, _, huniq⟩ :=
    valuationInertiaTorsionFree_existsUnique_lift V L hc K p F hF
  refine ⟨G, (huniq (G.comp s) ?_).trans (huniq φ (fun _ => rfl)).symm⟩
  intro x
  have hsx : s (q x) = valuationTateSpecialization V L hc p x :=
    valuationInertiaTorsionFreeSpecialization_mk V L hc K p x
  change G (s (q x)) = F x
  exact (congrArg G hsx).trans (LinearMap.congr_fun hG x)

end GoodReductionJacobian.RelativeGroupLaw
