/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.TameArithmeticCoverPrimaryTransport
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection

/-! # Native prime-to-characteristic primary groups of actual tame covers -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

universe u

variable (k E κ : Type u) [Field k] [Field E] [Field κ]
  [Algebra k E] [Algebra E κ] [Algebra k κ] [IsScalarTower k E κ]
  [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosure E κ]
  {C X V : Scheme.{u}} [IsIntegral C] [IsIntegral X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : X ⟶ C) [IsOpenImmersion j]
  (a : V ⟶ X) (d : V ⟶ Spec (.of E))
  (ha : a ≫ j ≫ c = d ≫ Spec.algebraMap k E)
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (y : Spec (.of Ω) ⟶ V) (x : Spec (.of Ω) ⟶ X) (hy : y ≫ a = x)
  (U : OpenSubgroup π₁ᵗ(c, j, x))

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) x
local notation "πt" => tameArithmeticProjection k κ c j x
local notation "t" => tameProjection c j x
local notation "q" => arithmeticFundamentalGroupHom E κ d y
local notation "B" => Subgroup.comap (Subgroup.subtype
  (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom πt))) (OpenSubgroup.toSubgroup U)
local notation "D" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom q)
local notation "r" => tameArithmeticGeometricProjection k κ c j x

local instance coverArithmeticKernel_compact : CompactSpace D := by
  let h : T2Space (Gal(κ/E)) := krullTopology_t2
  let : T1Space (Gal(κ/E)) := h.t1Space
  exact ContinuousMonoidHom.compactSpace_ker q

local instance tameCoverArithmeticKernel_compact : CompactSpace B :=
  (U.isClosed.preimage continuous_subtypeVal).isClosedEmbedding_subtypeVal.compactSpace

variable (e : π₁ᵉᵗ(y) ≃ₜ* Subgroup.comap (tameProjection c j x).toMonoidHom U.toSubgroup)
  (he : ∀ g, (e g).val = pointedFundamentalGroupHom a y x hy g)
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k))

include ha he in
omit [IsAlgClosure k κ] in
/-- The pointed comparison of the same curve cover restricts to the native
arithmetic kernel even when the arithmetic labels differ by conjugation. -/
theorem tameOpenCoverKernel_label (g : π₁ᵉᵗ(y)) : q g = 1 ↔ π (e g).val = 1 :=
  (arithmeticCover_pointed_ker_iff k E κ (j ≫ c) d a ha y x hy g).trans
    (iff_of_eq (congrArg (fun g : π₁ᵉᵗ(x) => π g = 1) (he g).symm))

local notation "label" => tameOpenCoverKernel_label k E κ c j a d ha y x hy U e he
/-- The actual geometric intersection of an open arithmetic cover is closed. -/
theorem tameOpenCoverGeometric_isClosed : IsClosed (B : Set ((πt).toMonoidHom.ker)) :=
  U.isClosed.preimage continuous_subtypeVal

local notation "closedB" => tameOpenCoverGeometric_isClosed k κ c j x U
local notation "A₀" => tameArithmeticCoverPrimaryEquiv k κ c j x ℓ hℓ B closedB

include ha he hℓ in
/-- An actual pointed cover of a tame open subgroup has the same native
geometric primary quotient as its geometric intersection with the tame group. -/
def tameOpenCoverArithmeticPrimaryEquiv :
    AbelianProPQuotient ℓ D ≃ₜ* AbelianProPQuotient ℓ B :=
  TwoPrimeSet.arithmeticModelCoverPrimaryEquiv (π).toMonoidHom (πt).toMonoidHom
    (t).toMonoidHom U.toSubgroup (q).toMonoidHom e label ℓ A₀

include ha he hℓ in
/-- The comparison on the actual geometric kernel preserves conjugation by
each arithmetic lift and its image on the given base curve. -/
theorem tameOpenCoverArithmeticPrimaryEquiv_conjugation (g : π₁ᵉᵗ(y))
    (v : AbelianProPQuotient ℓ D) :
    let A := tameOpenCoverArithmeticPrimaryEquiv k E κ c j a d ha y x hy U e he ℓ hℓ
    let cg := TwoPrimeSet.coverGeometricConjugation (πt).toMonoidHom.ker B (t (e g).val)
      (TwoPrimeSet.arithmeticModelCover_tame_normalizes (πt).toMonoidHom
        (t).toMonoidHom U.toSubgroup e g)
    A (TwoPrimeSet.primaryConjugation ℓ D g v) = AbelianProPQuotient.map ℓ cg (A v) := by
  exact TwoPrimeSet.arithmeticModelCoverPrimaryEquiv_conjugation (π).toMonoidHom (πt).toMonoidHom
    (t).toMonoidHom U.toSubgroup (q).toMonoidHom e label ℓ A₀
    (fun w => ⟨ContinuousMonoidHom.restrictPreimage r B w, rfl,
      tameArithmeticCoverPrimaryEquiv_apply_mk k κ c j x ℓ hℓ B closedB w⟩) g v

end EtaleFundamentalGroups.Tame
