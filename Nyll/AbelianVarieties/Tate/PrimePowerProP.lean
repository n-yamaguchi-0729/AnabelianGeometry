/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Tate.ContinuousRepresentation
public import Nyll.ProCGroups.Abelian.AbelianProPModule
public import Nyll.ProCGroups.ProC.ProPOfFiniteEmbedding

/-! # The pro-p topology of prime-power Tate modules with finite levels -/

@[expose] public section

noncomputable section

open CategoryTheory ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Completion

namespace TateModule

variable (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M]

private abbrev positivePrime (p : ℕ) [Fact p.Prime] : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩

local notation "p₀" => positivePrime p

attribute [local instance] FullTateModule.torsionLevelTopology
local instance (n : ℕ+) : DiscreteTopology (torsionLevel M n) := ⟨rfl⟩

/-- The native Tate group with finite prime-power torsion levels is
pro-p for its original, projection-defined topology. -/
theorem hasPGroupOpenNormalBasis_of_finite_levels
    (hfinite : ∀ n : ℕ, Finite (torsionLevel M ((⟨p, (Fact.out : p.Prime).pos⟩ : ℕ+) ^ n))) :
    HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) (Multiplicative (TateModule p M)) := by
  let S := Submonoid.powers p₀
  have (n : S) : Finite (torsionLevel M n.val) := by
    obtain ⟨j, hj⟩ := n.property
    rw [← hj]
    exact hfinite j
  let e := restrictedHomeomorph M p
  have : CompactSpace (RestrictedTateModule M
      (Submonoid.powers (⟨p, (Fact.out : p.Prime).pos⟩ : ℕ+))) := by
    change CompactSpace (RestrictedTateModule M S)
    infer_instance
  have : CompactSpace (TateModule p M) := e.symm.compactSpace
  have (n : ℕ) : Finite (Multiplicative (torsionLevel M (p₀ ^ n))) := hfinite n
  let H (n : ℕ) := FiniteGrp.of (Multiplicative (torsionLevel M (p₀ ^ n)))
  let pr (n : ℕ) := RestrictedTateModule.projection M S (Submonoid.pow p₀ n)
  let e₀ := restrictedEquiv p₀ M (Fact.out : p.Prime).two_le
  let f (n : ℕ) : Multiplicative (TateModule p M) →* (H n).toGrp.carrier :=
    ((pr n).comp e₀.toAddMonoidHom).toMultiplicative
  apply hasPGroupOpenNormalBasis_of_finiteCoordinates p
    (GrpCat.of (Multiplicative (TateModule p M))) ℕ H f
  · intro n
    change IsLocallyConstant (fun x : TateModule p M => pr n (e x))
    exact (IsLocallyConstant.iff_continuous _).mpr
      ((RestrictedTateModule.continuous_projection M S (Submonoid.pow p₀ n)).comp e.continuous)
  · intro x y hxy
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    funext n
    have heval (z : Multiplicative (TateModule p M)) :
        (f n z).toAdd.val = z.toAdd.val n :=
      evaluation_restrictedEquiv p₀ M (Fact.out : p.Prime).two_le z.toAdd n
    exact (heval x).symm.trans ((congrArg (fun a => a.toAdd.val) (hxy n)).trans (heval y))
  · intro n
    change IsPGroup p (Multiplicative (torsionLevel M (p₀ ^ n)))
    apply isPGroup_iff_pow_pow_eq_one.mpr
    intro x
    use n
    change (p ^ n : ℕ) • x.toAdd = 0
    exact Subtype.ext x.toAdd.property

end TateModule
