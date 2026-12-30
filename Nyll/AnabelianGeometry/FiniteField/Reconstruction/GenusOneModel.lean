/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.EtaleModulusMultiplicity
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GenusOneModulus
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.OpenAbelExtension

/-! # The two-point genus-one field map from geometric Abel differences -/

public section

universe u

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.GeneralizedJacobian
open scoped CategoryTheory.MonObj

namespace AlgebraicCurve.CurveModel

open Divisor

variable {K F L : Type u} [Field K] [IsAlgClosed K]
  [Field F] [Algebra K F] [Field L] [Algebra K L]
  (M : CurveModel K F) {d : ℕ} (D : RelEffCartierDiv M.toBase d (𝟙 (Spec (.of K))))
  (N : CurveModel K L) {d' : ℕ} (E : RelEffCartierDiv N.toBase d' (𝟙 (Spec (.of K))))

local notation "S" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "U₁" => Over.mk
  (Scheme.Opens.ι (modulusComplement (modulusCurveMap D)) ≫ M.toBase)
local notation "U₂" => Over.mk
  (Scheme.Opens.ι (modulusComplement (modulusCurveMap E)) ≫ N.toBase)

variable [GeometricallyIntegral M.toBase] [GeometricallyIntegral N.toBase]
  [IsCurveOver K F] [Algebra.EssFiniteType K F] [IsCurveOver K L] [Algebra.EssFiniteType K L]

local notation "J₁" => CommGrp.X (groupScheme M.toBase D)
local notation "J₂" => CommGrp.X (groupScheme N.toBase E)

/-- A geometric Abel diagram with étale boundary of size two gives a
field equivalence realizing the prescribed bijection of open points. -/
theorem exists_semilinear_of_genusOneAbel
    (f : (S ⟶ U₁) ≃ (S ⟶ U₂)) (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂))
    (hψ : ∀ x y : S ⟶ U₁, ψ (modulusAbelDifferencePoint M.toBase D x y) =
      modulusAbelDifferencePoint N.toBase E (f x) (f y))
    (hker : ∀ z, (N.functionFieldModulus E).toPic0 (M.modulusClassTransport D N E ψ z) = 0 ↔
      (M.functionFieldModulus D).toPic0 z = 0)
    (hg : genusFF K F = 1) (hg' : genusFF K L = 1) (b : S ⟶ U₁)
    (hD : Etale (modulusBaseMap D)) (hE : Etale (modulusBaseMap E))
    (hc : (M.functionFieldModulus D).support.card = 2) :
    ∃ (e : Place K F ≃ Place K L) (σ : K ≃+* K) (φ : F ≃+* L),
      (∀ x, e (M.modulusPlace D x) = N.modulusPlace E (f x)) ∧
      (∀ a : K, φ (algebraMap K F a) = algebraMap K L (σ a)) ∧
      ∀ v z, (e v).ord (φ z) = v.ord z := by
  obtain ⟨_, -, e, ⟨he, -, hpr, -⟩, -⟩ :=
    M.exists_extension_of_modulusClassTransport_ker D N E f ψ hψ hker
      (by rw [hg]; decide) (hg.trans hg'.symm) b
  have hu : N.functionFieldModulus E (e (M.modulusPlace D b)) = 0 := by
    rw [he, N.functionFieldModulus_modulusPlace_eq_zero]
  have hd : (e (M.modulusPlace D b)).deg = 1 := IsCurveOver.deg_eq_one_of_isAlgClosed _
  obtain ⟨σ, φ, hφ⟩ := Modulus.exists_semilinear_of_two_point_abel hg hg' e hpr
    _ _ hc (M.functionFieldModulus_eq_one_of_etale D hD)
    (N.functionFieldModulus_eq_one_of_etale E hE)
    (M.mem_modulusSupport_iff_of_extension D N E f e he)
    (M.modulusClassTransport D N E ψ) hker (M.modulusPlace D b)
    (M.functionFieldModulus_modulusPlace_eq_zero D b) hu (M.modulusPlace_deg_eq_one D b) hd (by
      intro v hv
      obtain ⟨x, rfl⟩ := M.exists_modulusPlace_eq D v hv
      rw [M.modulusClassTransport_classAbel D N E f ψ hψ b x, he x]
      generalize ht : e (M.modulusPlace D b) = t at hu hd ⊢
      have ht' := ht.symm.trans (he b)
      clear ht
      subst t
      rfl)
  exact ⟨e, σ, φ, he, hφ⟩

end AlgebraicCurve.CurveModel
