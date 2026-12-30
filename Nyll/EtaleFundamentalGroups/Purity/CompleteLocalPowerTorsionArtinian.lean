/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Purity.ModuleInjectiveHull
public import Nyll.EtaleFundamentalGroups.Purity.InjectiveHullFiniteLengthDual
public import Mathlib.RingTheory.HopkinsLevitzki
import StacksFrontier.RingTheory.Dualizing.ResidueFieldHull.ChainConditions

/-!
# Artinianness from a scalar kernel over a Noetherian local ring

An Artinian scalar kernel contains the socle, so the socle is finite over
the residue field. The power-torsion criterion of
[Tag 08Z8](https://stacks.math.columbia.edu/tag/08Z8) then applies.
-/

@[expose] public section

namespace EtaleFundamentalGroups.Purity

universe u v

open IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- A scalar kernel containing the socle gives the Artinian criterion
used with coefficient exact sequences in local cohomology. -/
theorem isArtinian_of_maximalIdealPower_torsion_of_artinian_scalarKernel
    (x : R) (hx : x ∈ maximalIdeal R)
    [IsArtinian R (LinearMap.ker (x • (LinearMap.id : M →ₗ[R] M)))]
    (hM : ∀ z : M, ∃ n : ℕ, ∀ a ∈ maximalIdeal R ^ n, a • z = 0) :
    IsArtinian R M := by
  have hle : Submodule.torsionBySet R M (maximalIdeal R) ≤
      LinearMap.ker (x • (LinearMap.id : M →ₗ[R] M)) := by
    intro z hz
    change x • z = 0
    exact (Submodule.mem_torsionBySet_iff
      (R := R) (M := M) (maximalIdeal R : Set R) z).mp hz ⟨x, hx⟩
  refine (Dualizing.isArtinian_iff_powerTorsion_and_finiteSocle R M).mpr ⟨?_, ?_⟩
  · intro z
    obtain ⟨n, hn⟩ := hM z
    exact ⟨n + 1, Nat.succ_pos n, fun a ha => hn a (Ideal.pow_le_pow_right n.le_succ ha)⟩
  · let S := Submodule.torsionBySet R M (maximalIdeal R : Set R)
    have hart : IsArtinian R S := isArtinian_of_le hle
    let hS : Module.IsTorsionBySet R S (maximalIdeal R : Set R) :=
      Submodule.torsionBySet_isTorsionBySet _
    let : Module (ResidueField R) S := hS.module
    let : IsScalarTower R (ResidueField R) S := hS.isScalarTower
    exact ((IsArtinianRing.tfae (R := ResidueField R) (M := S)).out 3 1).mp
      (isArtinian_of_tower R hart)

end EtaleFundamentalGroups.Purity
