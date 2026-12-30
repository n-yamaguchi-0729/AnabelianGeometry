/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.DisjointSpanCoefficients
public import Mathlib.RingTheory.KrullDimension.PID
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Restriction.ConstantExtensionValuationRing

public import Nyll.AlgebraicCurves.Places.Restriction.OrdEqSumDegEqDegComapEq

/-!
# Fibres over algebraically closed constants

Use the general residue-factor correspondence for a separable extension
of constants. All residue polynomials become linear here. The general
degree sum therefore counts the points in the fibre.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_natCard_setOf_comap_eq_eq_deg_of_linearDisjoint

noncomputable section

open Polynomial IsLocalRing
open _root_.AlgebraicCurve.Place.ConstantExtensionValuationRing

namespace AlgebraicCurve
open _root_.AlgebraicCurve
open AlgebraicCurves.Places.Proofs
open Place_ord_eq_and_sum_deg_eq_deg_of_comap_eq_of_linearDisjoint.AlgebraicCurve
namespace CFEFibre

section Residue

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem eq_zero_of_algebraMap_mem_nonunits (W : Place K F) {a : K}
    (ha : algebraMap K F a ∈ W.toValuationSubring.nonunits) : a = 0 := by
  apply (algebraMap K W.ResidueField).injective
  rw [map_zero]
  exact (CFEFibreGen.mem_nonunits_iff_residue_eq_zero W
    (algebraMap K W.toValuationSubring a)).mp ha

/-- The condition that the base field maps bijectively onto the residue field of the place. -/
def ResBij (W : Place K F) : Prop := Function.Bijective (algebraMap K W.ResidueField)

theorem resBij_of_isAlgClosed [IsAlgClosed K] [IsCurveOver K F] (W : Place K F) : ResBij W := by
  have := IsCurveOver.finiteResidue W
  exact W.residueConstants.bijective

/-- The residue map to `K` obtained from the bijectivity of the map to the residue field. -/
def resHom (W : Place K F) (hW : ResBij W) : W.toValuationSubring →ₐ[K] K :=
  (AlgEquiv.ofBijective (Algebra.ofId K W.ResidueField) hW).symm.toAlgHom.comp (residueₐ W)

theorem resHom_apply (W : Place K F) (hW : ResBij W) (g : W.toValuationSubring) :
    resHom W hW g = (RingEquiv.ofBijective (algebraMap K W.ResidueField) hW).symm
      (IsLocalRing.residue _ g) := by
  apply (RingEquiv.ofBijective (algebraMap K W.ResidueField) hW).injective
  rw [RingEquiv.apply_symm_apply]
  exact (AlgEquiv.ofBijective (Algebra.ofId K W.ResidueField) hW).apply_symm_apply (residueₐ W g)

theorem algebraMap_resHom (W : Place K F) (hW : ResBij W) (g : W.toValuationSubring) :
    algebraMap K W.ResidueField (resHom W hW g) = IsLocalRing.residue _ g := by
  exact (AlgEquiv.ofBijective (Algebra.ofId K W.ResidueField) hW).apply_symm_apply (residueₐ W g)

private theorem reduction (W : Place K F) (hW : ResBij W) (g : W.toValuationSubring) :
    (g : F) ∈ W.toValuationSubring.nonunits ↔ resHom W hW g = 0 := by
  rw [CFEFibreGen.mem_nonunits_iff_residue_eq_zero, ← algebraMap_resHom W hW,
    map_eq_zero (algebraMap K W.ResidueField)]

theorem resHom_spec (W : Place K F) (hW : ResBij W) (g : W.toValuationSubring) :
    (g : F) - algebraMap K F (resHom W hW g) ∈ W.toValuationSubring.nonunits := by
  apply (reduction W hW (g - algebraMap K W.toValuationSubring (resHom W hW g))).mpr
  rw [map_sub, AlgHom.commutes]
  exact sub_self _

theorem resHom_eq_iff (W : Place K F) (hW : ResBij W) (g : W.toValuationSubring) (a : K) :
    resHom W hW g = a ↔ (g : F) - algebraMap K F a ∈ W.toValuationSubring.nonunits := by
  have h := reduction W hW (g - algebraMap K W.toValuationSubring a)
  rw [map_sub, AlgHom.commutes, sub_eq_zero] at h
  exact h.symm

theorem resHom_aeval (W : Place K F) (hW : ResBij W) {x : F} (hx : x ∈ W.toValuationSubring)
    (P : K[X]) :
    resHom W hW ⟨aeval x P, CFEFibreGen.aeval_mem W hx P⟩ = P.eval (resHom W hW ⟨x, hx⟩) := by
  apply (algebraMap K W.ResidueField).injective
  rw [algebraMap_resHom, CFEFibreGen.residue_aeval_mk, ← algebraMap_resHom W hW,
    aeval_algebraMap_apply, coe_aeval_eq_eval]

end Residue

section AlphaW

variable {k K F₀ F : Type*} [Field k] [Field K] [Field F₀] [Field F]
  [Algebra k F₀] [Algebra K F] [Algebra F₀ F] [Algebra k K] [Algebra k F]
  [IsScalarTower k K F] [IsScalarTower k F₀ F]

local notation "ι" => algebraMap F₀ F

/-- The base-field residue of an integral element at a place above the original place. -/
def αv {v : Place k F₀} (W : Place K F) (hb : ResBij W) (hW : Over v W)
    (θ : v.toValuationSubring) : K :=
  resHom W hb ⟨ι (θ : F₀), CFEFibreGen.theta_mem hW θ⟩
omit [Algebra k K] [Algebra k F] [IsScalarTower k K F] [IsScalarTower k F₀ F] in
theorem theta_sub_alpha_mem {v : Place k F₀} {W : Place K F} (hb : ResBij W) (hW : Over v W)
    (θ : v.toValuationSubring) :
    ι (θ : F₀) - algebraMap K F (αv W hb hW θ) ∈ W.toValuationSubring.nonunits := by
  unfold αv; exact resHom_spec W hb ⟨_, CFEFibreGen.theta_mem hW θ⟩
omit [Algebra k K] [Algebra k F] [IsScalarTower k K F] [IsScalarTower k F₀ F] in
theorem alpha_eq_of_mem_nonunits {v : Place k F₀} {W : Place K F} (hb : ResBij W) (hW : Over v W)
    (θ : v.toValuationSubring) {a : K}
    (h : ι (θ : F₀) - algebraMap K F a ∈ W.toValuationSubring.nonunits) : αv W hb hW θ = a := by
  unfold αv; exact (resHom_eq_iff W hb ⟨_, CFEFibreGen.theta_mem hW θ⟩ a).mpr h

omit [Algebra k F] [IsScalarTower k F₀ F] in
theorem pi_ne_zero {v : Place k F₀} {π : v.toValuationSubring} (hπ : Irreducible π) :
    ι (π : F₀) ≠ 0 := by
  exact (map_ne_zero (algebraMap F₀ F)).mpr (fun e => hπ.ne_zero (Subtype.ext e))

omit [Algebra k K] [Algebra k F] [IsScalarTower k K F] [IsScalarTower k F₀ F] in
private theorem linearFactor {v : Place k F₀} {W : Place K F} (hb : ResBij W)
    (hW : Over v W) (θ : v.toValuationSubring) :
    CFEFibreGen.pW W hW θ = X - C (αv W hb hW θ) := by
  have eq : CFEFibreGen.αW W hW θ = algebraMap K W.ResidueField (αv W hb hW θ) :=
    (algebraMap_resHom W hb ⟨_, CFEFibreGen.theta_mem hW θ⟩).symm
  rw [CFEFibreGen.pW, eq, minpoly.eq_X_sub_C_of_algebraMap_inj _ hb.1]

omit [Algebra k K] [Algebra k F] [IsScalarTower k K F] [IsScalarTower k F₀ F] in
theorem mem_nonunits_iff_isRoot {v : Place k F₀} {W : Place K F} (hb : ResBij W) (hW : Over v W)
    {θ π : v.toValuationSubring} (hπ : Irreducible π) {r r' : F} (hr' : r' ∈ Rv K F v)
    {P : K[X]} (hr : r = aeval (ι (θ : F₀)) P + ι (π : F₀) * r') :
    r ∈ W.toValuationSubring.nonunits ↔ P.IsRoot (αv W hb hW θ) := by
  rw [CFEFibreGen.mem_nonunits_iff_pW_dvd hW hπ hr' hr, linearFactor hb, dvd_iff_isRoot]

theorem isRoot_alpha {v : Place k F₀} {W : Place K F} (hb : ResBij W) (hW : Over v W)
    {θ π : v.toValuationSubring} (hπ : Irreducible π) :
    ((minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K)).IsRoot (αv W hb hW θ) := by
  rw [← dvd_iff_isRoot, ← linearFactor hb hW θ]
  exact CFEFibreGen.pW_dvd_minpoly_map hW hπ

theorem not_isRoot_divByMonic {p : K[X]} (hsep : p.Separable) {a : K} (ha : p.IsRoot a) :
    ¬ (p /ₘ (X - C a)).IsRoot a := by
  intro bad
  apply not_isUnit_X_sub_C a
  apply hsep.squarefree
  exact (mul_dvd_mul_left (X - C a) (dvd_iff_isRoot.mpr bad)).trans
    (dvd_of_eq (mul_divByMonic_eq_iff_isRoot.mpr ha))

theorem e_notMem_nonunits {v : Place k F₀} {W : Place K F} (hb : ResBij W) (hW : Over v W)
    {θ π : v.toValuationSubring} (hπ : Irreducible π)
    (hsep : ((minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K)).Separable) :
    aeval (ι (θ : F₀)) (((minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K))
      /ₘ (X - C (αv W hb hW θ))) ∉ W.toValuationSubring.nonunits := by
  intro bad
  apply not_isRoot_divByMonic hsep (isRoot_alpha hb hW hπ (θ := θ))
  rw [← dvd_iff_isRoot, ← linearFactor hb hW θ]
  apply (CFEFibreGen.mem_nonunits_iff_pW_dvd (θ := θ) hW hπ (zero_mem (Rv K F v))
    (r := aeval (ι (θ : F₀)) (CFEFibreGen.qW W hW θ)) (P := CFEFibreGen.qW W hW θ)
    (by rw [mul_zero, add_zero])).mp
  rw [CFEFibreGen.qW, linearFactor hb]
  exact bad

theorem e_mul_eq {v : Place k F₀} [Module.Finite k v.ResidueField] {W : Place K F}
    (hb : ResBij W) (hW : Over v W) {θ π : v.toValuationSubring} (hπ : Irreducible π)
    (hθ : IntermediateField.adjoin k {IsLocalRing.residue _ θ} = ⊤)
    {r : F} (hr : r ∈ Rv K F v) (hru : r ∈ W.toValuationSubring.nonunits) :
    ∃ r₂ ∈ Rv K F v,
      aeval (ι (θ : F₀)) (((minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K))
        /ₘ (X - C (αv W hb hW θ))) * r = ι (π : F₀) * r₂ := by
  rw [← linearFactor hb hW θ]
  exact CFEFibreGen.e_mul_eq hW hπ hθ hr hru

end AlphaW

section Uniqueness

variable {k K F₀ F : Type*} [Field k] [Field K] [Field F₀] [Field F]
  [Algebra k F₀] [Algebra K F] [Algebra F₀ F] [Algebra k K] [Algebra k F]
  [IsScalarTower k K F] [IsScalarTower k F₀ F]

theorem nonunits_iff_of_alpha_eq {v : Place k F₀} [Module.Finite k v.ResidueField]
    {W₁ W₂ : Place K F} (hb₁ : ResBij W₁) (hb₂ : ResBij W₂) (hW₁ : Over v W₁) (hW₂ : Over v W₂)
    {θ π : v.toValuationSubring} (hπ : Irreducible π)
    (hθ : IntermediateField.adjoin k {IsLocalRing.residue _ θ} = ⊤)
    (hα : αv W₁ hb₁ hW₁ θ = αv W₂ hb₂ hW₂ θ) {r : F} (hr : r ∈ Rv K F v) :
    r ∈ W₁.toValuationSubring.nonunits ↔ r ∈ W₂.toValuationSubring.nonunits := by
  exact CFEFibreGen.nonunits_iff_of_pW_eq hW₁ hW₂ hπ hθ
    (by rw [linearFactor hb₁, linearFactor hb₂, hα]) hr

theorem eq_of_alpha_eq {v : Place k F₀} [Module.Finite k v.ResidueField]
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
    {W₁ W₂ : Place K F} (hb₁ : ResBij W₁) (hb₂ : ResBij W₂) (hW₁ : Over v W₁) (hW₂ : Over v W₂)
    {θ π : v.toValuationSubring} (hπ : Irreducible π)
    (hθ : IntermediateField.adjoin k {IsLocalRing.residue _ θ} = ⊤)
    (hsep : ((minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K)).Separable)
    (hα : αv W₁ hb₁ hW₁ θ = αv W₂ hb₂ hW₂ θ) : W₁ = W₂ := by
  exact CFEFibreGen.eq_of_pW_eq hgen hW₁ hW₂ hπ hθ hsep
    (by rw [linearFactor hb₁, linearFactor hb₂, hα])

end Uniqueness

section Existence

variable {k K F₀ F : Type*} [Field k] [Field K] [Field F₀] [Field F]
  [Algebra k F₀] [Algebra K F] [Algebra F₀ F] [Algebra k K] [Algebra k F]
  [IsScalarTower k K F] [IsScalarTower k F₀ F]

local notation "ι" => algebraMap F₀ F

theorem aeval_divByMonic_ne
    (hLD : ∀ (n : ℕ) (f : Fin n → F₀) (c : Fin n → K), LinearIndependent k f →
      ∑ i, algebraMap K F (c i) * algebraMap F₀ F (f i) = 0 → ∀ i, c i = 0)
    (v : Place k F₀) [Module.Finite k v.ResidueField] {θ π : v.toValuationSubring}
    (hπ : Irreducible π) {α : K}
    (hα : ((minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K)).IsRoot α)
    {r₀ : F} (hr₀ : r₀ ∈ Rv K F v) :
    aeval (ι (θ : F₀)) (((minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K))
      /ₘ (X - C α)) ≠ ι (π : F₀) * r₀ := by
  have monic := (minpoly.monic (IsIntegral.of_finite k (IsLocalRing.residue _ θ))).map
    (algebraMap k K)
  have prod := mul_divByMonic_eq_iff_isRoot.mpr hα
  refine aeval_ne_pi_mul hLD v hπ ?_ ?_ hr₀
  · exact fun eq => monic.ne_zero (prod.symm.trans (by rw [eq, mul_zero]))
  · rw [natDegree_divByMonic _ (monic_X_sub_C α), natDegree_map, natDegree_X_sub_C]
    exact Nat.sub_lt (minpoly.natDegree_pos (IsIntegral.of_finite k _)) Nat.one_pos

theorem exists_place_of_isRoot
    (hLD : ∀ (n : ℕ) (f : Fin n → F₀) (c : Fin n → K), LinearIndependent k f →
      ∑ i, algebraMap K F (c i) * algebraMap F₀ F (f i) = 0 → ∀ i, c i = 0)
    (hsepx : ∃ x : F, FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F ∧
      Algebra.IsSeparable (IntermediateField.adjoin K ({x} : Set F)) F)
    (hb : ∀ W : Place K F, ResBij W)
    (v : Place k F₀) [Module.Finite k v.ResidueField] {θ π : v.toValuationSubring}
    (hπ : Irreducible π) {α : K}
    (hα : ((minpoly k (IsLocalRing.residue _ θ)).map (algebraMap k K)).IsRoot α) :
    ∃ W : Place K F, ∃ hW : Over v W, αv W (hb W) hW θ = α := by
  obtain ⟨W, over, eq⟩ := CFEFibreGen.exists_place_of_factor hLD hsepx v hπ
    (monic_X_sub_C α) (irreducible_X_sub_C α) (dvd_iff_isRoot.mpr hα)
  refine ⟨W, over, ?_⟩
  rw [linearFactor (hb W)] at eq
  exact C_injective (sub_right_inj.mp eq)

end Existence

section EssFinite

variable {k K F₀ F : Type*} [Field k] [Field K] [Field F₀] [Field F]
  [Algebra k F₀] [Algebra K F] [Algebra F₀ F] [Algebra k K] [Algebra k F]
  [IsScalarTower k K F] [IsScalarTower k F₀ F]

theorem essFiniteType_of_gen (hfg : ∃ s : Finset F₀, IntermediateField.adjoin k (s : Set F₀) = ⊤)
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤) :
    Algebra.EssFiniteType K F := by
  classical
  obtain ⟨s, hs⟩ := hfg
  let σ := IsScalarTower.toAlgHom k F₀ F
  let L := IntermediateField.adjoin K (σ '' (s : Set F₀))
  have bound : (⊤ : IntermediateField k F₀) ≤ (L.restrictScalars k).comap σ := by
    rw [← hs]
    exact IntermediateField.adjoin_le_iff.mpr fun x hx =>
      IntermediateField.subset_adjoin K _ (Set.mem_image_of_mem σ hx)
  apply IntermediateField.fg_top_iff.mp
  refine ⟨s.image σ, ?_⟩
  rw [Finset.coe_image]
  apply top_unique
  rw [← hgen]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨x, rfl⟩
  exact bound (show x ∈ (⊤ : IntermediateField k F₀) from trivial)

end EssFinite

end CFEFibre
end AlgebraicCurve

open _root_.AlgebraicCurve AlgebraicCurve AlgebraicCurve.CFEFibre Polynomial in
theorem _root_.AlgebraicCurve.Place.natCard_setOf_comap_eq_eq_deg_of_linearDisjoint
    {k K F₀ F : Type*} [Field k] [PerfectField k] [Field K] [IsAlgClosed K]
    [Field F₀] [Field F] [Algebra k F₀] [Algebra K F] [Algebra F₀ F]
    [Algebra k K] [Algebra k F] [IsScalarTower k K F] [IsScalarTower k F₀ F]
    [AlgebraicCurve.IsCurveOver k F₀] [AlgebraicCurve.IsCurveOver K F]
    (hfg : ∃ s : Finset F₀, IntermediateField.adjoin k (s : Set F₀) = ⊤)
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
    (hLD : ∀ (n : ℕ) (f : Fin n → F₀) (c : Fin n → K), LinearIndependent k f →
      ∑ i, algebraMap K F (c i) * algebraMap F₀ F (f i) = 0 → ∀ i, c i = 0)
    (v : AlgebraicCurve.Place k F₀) :
    {W : AlgebraicCurve.Place K F |
        W.toValuationSubring.comap (algebraMap F₀ F) = v.toValuationSubring}.Finite ∧
    Nat.card {W : AlgebraicCurve.Place K F |
        W.toValuationSubring.comap (algebraMap F₀ F) = v.toValuationSubring} = v.deg ∧
    ∀ W₁ W₂ : AlgebraicCurve.Place K F,
      W₁.toValuationSubring.comap (algebraMap F₀ F) = v.toValuationSubring →
      W₂.toValuationSubring.comap (algebraMap F₀ F) = v.toValuationSubring →
      (∀ f : F₀, f ∈ v.toValuationSubring → ∀ a : K,
        algebraMap F₀ F f - algebraMap K F a ∈ W₁.toValuationSubring.nonunits →
        algebraMap F₀ F f - algebraMap K F a ∈ W₂.toValuationSubring.nonunits) →
      W₁ = W₂ := by
  classical
  have := IsCurveOver.finiteResidue v
  have : Algebra.IsAlgebraic k v.ResidueField := Algebra.IsAlgebraic.of_finite k _
  have : Algebra.IsSeparable k v.ResidueField := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have := essFiniteType_of_gen hfg hgen
  obtain ⟨t, _, fin, sep⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  obtain ⟨finite, _, degrees⟩ := Place.ord_eq_and_sum_deg_eq_deg_of_comap_eq_of_linearDisjoint
    ⟨t, fin, sep⟩ hgen hLD v
  refine ⟨finite, ?_, ?_⟩
  · rw [Nat.card_eq_card_finite_toFinset finite]
    simpa only [IsCurveOver.deg_eq_one_of_isAlgClosed, Finset.sum_const,
      smul_eq_mul, mul_one] using degrees finite.toFinset (fun W => finite.mem_toFinset)
  intro W U hw hu same
  obtain ⟨z, gen⟩ := Field.exists_primitive_element k v.ResidueField
  obtain ⟨θ, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨π, irr⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  have hw' := resBij_of_isAlgClosed W
  have hu' := resBij_of_isAlgClosed U
  exact eq_of_alpha_eq hgen hw' hu' hw hu irr gen
    (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable k (IsLocalRing.residue _ θ)))
    (alpha_eq_of_mem_nonunits hu' hu θ
      (same θ θ.property _ (theta_sub_alpha_mem hw' hw θ))).symm

end
end AlgebraicCurves.Places.Proofs.Place_natCard_setOf_comap_eq_eq_deg_of_linearDisjoint
end ProofImplementation

attribute [-simp] AlgebraicCurve.Place.differentialCoeff_zero
attribute [-simp] AlgebraicCurve.Place.differentialCoeff_dCoord
