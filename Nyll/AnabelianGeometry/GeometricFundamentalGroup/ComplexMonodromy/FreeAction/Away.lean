/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.FreeAction.RigidMaps
public import Mathlib.RingTheory.RingHom.Etale

/-!
# Freeness above an étale principal open

When the localized map is étale, the localized algebra is formally
unramified over the original base. The rigidity of algebra maps can
therefore be tested at any point where the base denominator is nonzero.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

variable {R B F : Type*} [CommRing R] [CommRing B] [Algebra R B] [Field F]

/-- Étaleness of the map on a principal open gives formal unramifiedness
over the original base as well. -/
theorem formallyUnramified_of_etale_away (r : R)
    (het : (Localization.awayMap (algebraMap R B) r).Etale) :
    Algebra.FormallyUnramified R (Localization.Away (algebraMap R B r)) := by
  have h : (algebraMap R (Localization.Away r)).FormallyUnramified :=
    RingHom.formallyUnramified_algebraMap.mpr inferInstance
  have hcomp := h.comp (RingHom.Etale.formallyUnramified _ het)
  unfold Localization.awayMap IsLocalization.Away.map at hcomp
  rw [IsLocalization.map_comp, ← IsScalarTower.algebraMap_eq R B,
    RingHom.formallyUnramified_algebraMap] at hcomp
  exact hcomp

/-- Two endomorphisms agreeing at a point of the étale locus coincide.
In particular the stabilizer of such a point in the automorphism group
of a Noetherian domain is trivial. -/
theorem eq_of_point_eq_of_etale_away [IsDomain B] [IsNoetherianRing B] (r : R)
    (het : (Localization.awayMap (algebraMap R B) r).Etale)
    (p : B →+* F) (hr : p (algebraMap R B r) ≠ 0)
    {σ τ : B →ₐ[R] B} (h : ∀ b, p (σ b) = p (τ b)) : σ = τ := by
  have := formallyUnramified_of_etale_away r het
  refine eq_of_point_eq_of_formallyUnramified_localization
    (Submonoid.powers (algebraMap R B r)) (Localization.Away (algebraMap R B r)) p ?_ h
  rintro ⟨_, n, rfl⟩
  change p (σ (algebraMap R B r ^ n)) ≠ 0
  rw [map_pow, σ.commutes, map_pow]
  exact pow_ne_zero n hr

/-- For a faithful action by algebra endomorphisms, evaluation at a point
above the étale open distinguishes all elements of the acting monoid. -/
theorem injective_point_orbit_of_etale_away [IsDomain B] [IsNoetherianRing B]
    (G : Type*) [Monoid G] [MulSemiringAction G B] [SMulCommClass G R B] [FaithfulSMul G B]
    (r : R) (het : (Localization.awayMap (algebraMap R B) r).Etale)
    (p : B →+* F) (hr : p (algebraMap R B r) ≠ 0) :
    Function.Injective (fun (g : G) (b : B) => p (g • b)) := by
  intro g k he
  have h := eq_of_point_eq_of_etale_away r het p hr
    (σ := MulSemiringAction.toAlgHom R B g) (τ := MulSemiringAction.toAlgHom R B k)
    (fun b => congrFun he b)
  exact eq_of_smul_eq_smul fun b : B => DFunLike.congr_fun h b

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
