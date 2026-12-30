/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.UnramifiedHopfTranslation
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.FractionHopfSubalgebra
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.InvariantConstantCharacter
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.RationalRestrictionReduction

/-!
# Invariant constant quotients over an unramified DVR

The saturated lattice in the generic pullback of a constant quotient is a
finite flat Hopf algebra. On its rational points the reduction kernel is
torsion-free. Clearing a denominator on a single indicator function then
detects the image of each point in the quotient.
-/

@[expose] public section

open scoped TensorProduct nonZeroDivisors FiniteGroupFunctions
open WithConv

namespace HopfAlgebra

universe u v

variable {R A S K L : Type u} {p : ℕ} [Fact p.Prime]
variable [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [Algebra ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
variable [CommRing A] [HopfAlgebra R A] [Module.Finite R A] [Module.Flat R A]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
variable [CommRing S] [IsIntegrallyClosed S] [IsLocalRing S] [Algebra R S]
variable [Algebra S L] [IsFractionRing S L] [IsScalarTower R S L]
variable [IsLocalHom (algebraMap R S)]

local notation "Aₖ" => K ⊗[R] A

omit [Module.Flat R A] in
private theorem unramified_rational_restriction
    (hp : p ≠ 2) (hun : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)})
    {B : Type u} [CommRing B] [HopfAlgebra R B] [Module.Finite R B] [Module.IsTorsionFree R B]
    (q : B →ₐc[R] A) (x : WithConv (A →ₐ[R] L)) (hfinite : IsOfFinOrder x)
    (hx : ∀ a : A, IsLocalRing.residue S (SchemeTheory.integralPointLift R S L A x.ofConv a) =
      IsLocalRing.residue S (algebraMap R S (Bialgebra.counitAlgHom R A a)))
    (hrat : ∀ b : B, x (q b) ∈ (IsScalarTower.toAlgHom R K L).range) :
    pointRestrict (L := L) q x = 1 := by
  let k := IsScalarTower.toAlgHom R K L
  let u := x.ofConv.comp (q : B →ₐ[R] A)
  let ek := AlgEquiv.ofInjective k k.injective
  let y := toConv (ek.symm.toAlgHom.comp (u.codRestrict k.range hrat))
  have hyx : k.comp y.ofConv = u := by
    apply AlgHom.ext
    intro b
    change ((ek (ek.symm (u.codRestrict k.range hrat b)) : k.range) : L) = u b
    exact congrArg Subtype.val (ek.apply_symm_apply (u.codRestrict k.range hrat b))
  let j := Algebra.ofId R S
  let : IsLocalHom j.toRingHom := inferInstanceAs (IsLocalHom (algebraMap R S))
  let E := SchemeTheory.integralConvolutionPointEquiv R B K
  let yR := E.symm y
  have hred (b : B) : IsLocalRing.residue R (yR b) =
      IsLocalRing.residue R (Bialgebra.counitAlgHom R B b) := by
    have h := SchemeTheory.integralPointLift_residue_eq_of_comp j k
      (fun r => (IsScalarTower.algebraMap_apply R S L r).symm.trans (k.commutes r).symm)
      (q : B →ₐ[R] A) x.ofConv y.ofConv hyx (Bialgebra.counitAlgHom R A) hx b
    exact h.trans (congrArg (IsLocalRing.residue R)
      (DFunLike.congr_fun q.counitAlgHom_comp b))
  let s := pointMapCoefficients (B := B) k
  have hs : s y = pointRestrict (L := L) q x := congrArg toConv hyx
  have hfin : IsOfFinOrder yR := by
    obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hfinite
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
    apply E.injective
    have hi : Function.Injective s := by
      intro a b hab
      apply ofConv_injective
      apply AlgHom.ext
      intro z
      apply k.injective
      exact congrArg (fun t : WithConv (B →ₐ[R] L) => t z) hab
    apply hi
    rw [map_pow, map_pow, show E yR = y from E.apply_symm_apply y, hs, ← map_pow, he,
      map_one, map_one, map_one]
  have h := eq_one_of_unramified_trivial_reduction hp hun yR hfin hred
  rw [← hs, ← E.apply_symm_apply y]
  exact (congrArg (s.comp E.toMonoidHom) h).trans (map_one _)

/-- An invariant finite quotient of the geometric points of a finite flat
group scheme kills the entire kernel of reduction over an unramified DVR. -/
theorem eq_one_for_unramified_invariant_character
    [IsSepClosed L] [IsGalois K L] [Algebra.Etale K Aₖ]
    {G : Type v} [Finite G] [Group G]
    (hp : p ≠ 2) (hun : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)})
    (χ : WithConv (A →ₐ[R] L) →* G)
    (hχ : ∀ (σ : L ≃ₐ[K] L) (x : WithConv (A →ₐ[R] L)),
      χ (extendPoint (σ.restrictScalars R).toAlgHom x) = χ x)
    (x : WithConv (A →ₐ[R] L)) (hfinite : IsOfFinOrder x)
    (hx : ∀ a : A, IsLocalRing.residue S (SchemeTheory.integralPointLift R S L A x.ofConv a) =
      IsLocalRing.residue S (algebraMap R S (Bialgebra.counitAlgHom R A a))) :
    χ x = 1 := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let E := scalarExtensionPointsEquiv R K A L
  let ψ := χ.comp E.toMonoidHom
  have hψ (σ : L ≃ₐ[K] L) (φ : Aₖ →ₐ[K] L) :
      ψ (toConv (σ.toAlgHom.comp φ)) = ψ (toConv φ) :=
    hχ σ (E (toConv φ))
  obtain ⟨g, hg⟩ :=
    SchemeTheory.InvariantPointDescent.exists_bialgebraPullback_of_invariant ψ hψ
  let C := (g : (G → K) →ₐ[K] Aₖ).range
  let B := fractionLattice C
  obtain ⟨hB, q, _, hq⟩ := exists_fractionLattice_hopfAlgebra (R := R) g
  let : HopfAlgebra R B := hB
  let : Algebra R B := hB.toBialgebra.toAlgebra
  let qₐ := (q : B →ₐ[R] A)
  have hqv (b : B) : qₐ b = b.val := hq b
  have hqi : Function.Injective qₐ := by
    intro a b hab
    exact Subtype.ext ((hqv a).symm.trans (hab.trans (hqv b)))
  let : Module.Finite R B := Module.Finite.of_injective qₐ.toLinearMap hqi
  let : Module.IsTorsionFree R B :=
    Function.Injective.moduleIsTorsionFree qₐ hqi (fun r b => map_smul qₐ r b)
  have hev (z : WithConv (A →ₐ[R] L)) (a : A) : E.symm z (1 ⊗ₜ[R] a) = z a :=
    congrArg (fun t : WithConv (A →ₐ[R] L) => t a) (E.apply_symm_apply z)
  have hrat (b : B) : x (q b) ∈ (IsScalarTower.toAlgHom R K L).range := by
    obtain ⟨c, hc⟩ := (show (1 ⊗ₜ[R] b.val : Aₖ) ∈ C from b.property)
    refine ⟨c (ψ (E.symm x)), ?_⟩
    change algebraMap K L (c (ψ (E.symm x))) = x (qₐ b)
    change (g : (G → K) →ₐ[K] Aₖ) c = 1 ⊗ₜ[R] b.val at hc
    rw [← hg, hc, hev, hqv]
  have he := unramified_rational_restriction hp hun q x hfinite hx hrat
  by_contra hne
  let c : G → K := fun z => if z = χ x then 1 else 0
  obtain ⟨⟨a, s⟩, ha⟩ := IsLocalizedModule.surj R⁰ (TensorProduct.mk R K A 1) (g c)
  change (s : R) • (g c : Aₖ) = 1 ⊗ₜ[R] a at ha
  have haB : a ∈ B := by
    change (1 ⊗ₜ[R] a : Aₖ) ∈ C
    rw [← ha, ← algebraMap_smul K (s : R)]
    exact C.toSubmodule.smul_mem (algebraMap R K (s : R)) (show g c ∈ C from ⟨c, rfl⟩)
  have hqa : x a = (1 : WithConv (A →ₐ[R] L)) a := by
    rw [← map_one (pointRestrict (L := L) q)] at he
    have h := congrArg (fun t : WithConv (B →ₐ[R] L) => t ⟨a, haB⟩) he
    change x (qₐ ⟨a, haB⟩) = (1 : WithConv (A →ₐ[R] L)) (qₐ ⟨a, haB⟩) at h
    rwa [hqv] at h
  have hm (z : WithConv (A →ₐ[R] L)) :
      z a = algebraMap K L (algebraMap R K (s : R)) * algebraMap K L (c (χ z)) := by
    rw [← hev, ← ha, ← algebraMap_smul K (s : R)]
    change (E.symm z).ofConv ((algebraMap R K (s : R)) • g c) = _
    rw [map_smul, Algebra.smul_def]
    have h := hg c (E.symm z)
    change _ = algebraMap K L (c (χ (E (E.symm z)))) at h
    rw [E.apply_symm_apply] at h
    exact congrArg (fun a => algebraMap K L (algebraMap R K (s : R)) * a) h
  rw [hm, hm, map_one, show c (χ x) = 1 by simp only [c, ↓reduceIte],
    show c 1 = 0 by simp only [c, Ne.symm hne, ↓reduceIte],
    map_one, map_zero, mul_one, mul_zero] at hqa
  exact nonZeroDivisors.coe_ne_zero s
    ((IsFractionRing.injective R K) ((algebraMap K L).injective
      (hqa.trans (by rw [map_zero, map_zero]))))

end HopfAlgebra
