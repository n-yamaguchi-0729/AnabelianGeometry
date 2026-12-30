/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.EtaleModulusMultiplicity
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelLowGenusModulus
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelOpenExtension
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.OpenAbelExtension

/-! # Geometric Abel differences on punctured curves of low genus -/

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

/-- At least three punctures determine the low-genus field from an Abel
diagram. In genus zero it is enough to start from an arbitrary boundary
bijection, which the torus calculation then corrects. -/
theorem exists_semilinear_of_lowGenusAbel
    (f : (S ⟶ U₁) ≃ (S ⟶ U₂)) (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂))
    (hψ : ∀ x y : S ⟶ U₁, ψ (modulusAbelDifferencePoint M.toBase D x y) =
      modulusAbelDifferencePoint N.toBase E (f x) (f y))
    (hker : ∀ z, (N.functionFieldModulus E).toPic0 (M.modulusClassTransport D N E ψ z) = 0 ↔
      (M.functionFieldModulus D).toPic0 z = 0)
    (hg : genusFF K F ≤ 1) (hg' : genusFF K F = genusFF K L) (b : S ⟶ U₁)
    (hD : Etale (modulusBaseMap D)) (hE : Etale (modulusBaseMap E))
    (hc : 3 ≤ (M.functionFieldModulus D).support.card)
    (hc' : (M.functionFieldModulus D).support.card = (N.functionFieldModulus E).support.card) :
    ∃ (e : Place K F ≃ Place K L) (σ : K ≃+* K) (φ : F ≃+* L),
      (∀ x, e (M.modulusPlace D x) = N.modulusPlace E (f x)) ∧
      (∀ a : K, φ (algebraMap K F a) = algebraMap K L (σ a)) ∧
      ∀ v z, (e v).ord (φ z) = v.ord z := by
  have hext : ∃ e : Place K F ≃ Place K L,
      (∀ x, e (M.modulusPlace D x) = N.modulusPlace E (f x)) ∧
      ∀ A : Divisor K F, IsPrincipal (Finsupp.domCongr e A) ↔ A.IsPrincipal := by
    rcases Nat.eq_zero_or_pos (genusFF K F) with h | h
    · obtain ⟨e, he⟩ := exists_extension_of_open_injections
        (M.modulusPlace D) (N.modulusPlace E) (M.modulusPlace_injective D)
        (N.modulusPlace_injective E) f (M.compl_range_modulusPlace D)
        (N.compl_range_modulusPlace E) hc'
      refine ⟨e, he, fun A => ?_⟩
      rw [Modulus.principal_iff_degree_of_genus_zero (hg'.symm.trans h), degree_domCongr,
        Modulus.principal_iff_degree_of_genus_zero h]
    · obtain ⟨_, -, e, ⟨he, -, hpr, -⟩, -⟩ :=
        M.exists_extension_of_modulusClassTransport_ker D N E f ψ hψ hker h hg' b
      exact ⟨e, he, hpr⟩
  obtain ⟨e, he, hpr⟩ := hext
  have hu : N.functionFieldModulus E (e (M.modulusPlace D b)) = 0 := by
    rw [he, N.functionFieldModulus_modulusPlace_eq_zero]
  have hd : (e (M.modulusPlace D b)).deg = 1 := IsCurveOver.deg_eq_one_of_isAlgClosed _
  obtain ⟨e', σ, φ, he', hφ⟩ := Modulus.exists_semilinear_of_low_genus_abel hg e hpr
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
  refine ⟨e', σ, φ, fun x => (he' _ ?_).trans (he x), hφ⟩
  rw [Finsupp.mem_support_iff, not_not]
  exact M.functionFieldModulus_modulusPlace_eq_zero D x

end AlgebraicCurve.CurveModel
