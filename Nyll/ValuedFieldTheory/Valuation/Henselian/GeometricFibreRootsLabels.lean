/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.Henselian.RootsOfUnity
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Roots of unity on both geometric fibres of a strict valuation ring -/

@[expose] public section

noncomputable section

namespace ValuationSubring

/-- The same integral roots supply the literal coefficient labels on the
generic and closed fibres, with their actual field and residue maps. -/
theorem exists_geometricFibreRootsEquiv
    {F K : Type*} [Field F] [Field K] [IsAlgClosed K]
    (R : ValuationSubring F) [IsAlgClosed (IsLocalRing.ResidueField R)]
    [HenselianRing R (IsLocalRing.maximalIdeal R)]
    (e : R →+* K) (he : Function.Injective e) (n : ℕ+) (hn : IsUnit ((n : ℕ) : R)) :
    Finite (rootsOfUnity (n : ℕ) R) ∧
      ∃ (μs : rootsOfUnity (n : ℕ) R ≃* rootsOfUnity (n : ℕ) (IsLocalRing.ResidueField R))
        (μη : rootsOfUnity (n : ℕ) R ≃* rootsOfUnity (n : ℕ) K),
        (∀ ζ, μs ζ = restrictRootsOfUnity (IsLocalRing.residue R) (n : ℕ) ζ) ∧
        (∀ ζ, μη ζ = restrictRootsOfUnity e (n : ℕ) ζ) := by
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let k := IsLocalRing.ResidueField R
  have hns : IsUnit ((n : ℕ) : k) := by
    simpa only [map_natCast] using hn.map (IsLocalRing.residue R)
  have hnη : IsUnit ((n : ℕ) : K) := by simpa only [map_natCast] using hn.map e
  let : NeZero ((n : ℕ) : k) := ⟨hns.ne_zero⟩
  let : NeZero ((n : ℕ) : K) := ⟨hnη.ne_zero⟩
  let μs := MulEquiv.ofBijective (restrictRootsOfUnity (IsLocalRing.residue R) (n : ℕ))
    ⟨R.rootsOfUnityReduction_injective (n : ℕ), R.rootsOfUnityReduction_surjective (n : ℕ)⟩
  let : Finite (rootsOfUnity (n : ℕ) R) := Finite.of_equiv _ μs.symm.toEquiv
  have hInjective : Function.Injective (restrictRootsOfUnity e (n : ℕ)) := by
    intro x y hxy
    apply rootsOfUnity.coe_injective
    apply he
    exact congrArg (fun z : rootsOfUnity (n : ℕ) K ↦ ((z : Kˣ) : K)) hxy
  have hCard :
      Nat.card (rootsOfUnity (n : ℕ) R) = Nat.card (rootsOfUnity (n : ℕ) K) :=
    (Nat.card_congr μs.toEquiv).trans ((HasEnoughRootsOfUnity.natCard_rootsOfUnity k n).trans
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity K n).symm)
  let μη := MulEquiv.ofBijective (restrictRootsOfUnity e (n : ℕ))
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨hInjective, hCard⟩)
  exact ⟨inferInstance, μs, μη, fun _ ↦ rfl, fun _ ↦ rfl⟩

end ValuationSubring
