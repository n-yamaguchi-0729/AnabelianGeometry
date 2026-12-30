/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.RelativeAbelianSpecialization

/-! # Naturality of the full relative abelian lift through the proper family -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

universe u

/-- The full relative abelian lift is natural in maps that commute with the
closed fibre and with its map to the proper family. -/
theorem relativeAbelianLift_natural_of_proper_square
    {S T P S' T' P' A A' : Type u}
    [Group S] [Group T] [Group P] [Group S'] [Group T'] [Group P'] [CommGroup A] [CommGroup A']
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace P]
    [TopologicalSpace S'] [TopologicalSpace T'] [TopologicalSpace P']
    [TopologicalSpace A] [TopologicalSpace A']
    [IsTopologicalGroup S] [IsTopologicalGroup T] [IsTopologicalGroup A]
    [IsTopologicalGroup A'] [CompactSpace S] [CompactSpace T] [CompactSpace A]
    [CompactSpace A'] [T2Space A] [T2Space A'] [TotallyDisconnectedSpace A']
    (p : ℕ) [Fact p.Prime]
    (s : S →ₜ* T) (s' : S' →ₜ* T') (j : T →ₜ* P) (j' : T' →ₜ* P')
    (a : S →ₜ* S') (b : T →ₜ* T') (d : P →ₜ* P') (e : A →ₜ* A')
    (h₁ : ∀ w, b (s w) = s' (a w)) (h₂ : ∀ z, j' (b z) = d (j z))
    (hProper : Function.Surjective (j.comp s))
    (hPrimeTo : Function.Surjective (AbelianProSigmaQuotient.map (Set.singleton p)ᶜ s))
    (r : T →ₜ* A) (r' : T' →ₜ* A')
    (hClosed : ∀ w, r' (s' (a w)) = e (r (s w)))
    (rₚ : P →ₜ* A ⧸ proCResidualCore (FiniteGroupClass.pGroup p) A)
    (rₚ' : P' →ₜ* A' ⧸ proCResidualCore (FiniteGroupClass.pGroup p) A')
    (hr : ∀ z, (primaryQuotientPair p A (r z)).1 = rₚ (j z))
    (hr' : ∀ z, (primaryQuotientPair p A' (r' z)).1 = rₚ' (j' z)) :
    ∀ z, r' (b z) = e (r z) := by
  have hPrimary (x : A) : (primaryQuotientPair p A' (e x)).1 =
      primaryQuotientMap p e (primaryQuotientPair p A x).1 :=
    (primaryQuotientMap_apply_mk p e x).symm
  have hp (v : P) : rₚ' (d v) = primaryQuotientMap p e (rₚ v) := by
    obtain ⟨w, rfl⟩ := hProper v
    change rₚ' (d (j (s w))) = primaryQuotientMap p e (rₚ (j (s w)))
    rw [← h₂, ← hr', h₁, hClosed, hPrimary, hr]
  have hNat : r'.comp b = e.comp r := by
    apply relativeAbelianLift_ext_of_primeTo_comparison p s hPrimeTo
    · apply ContinuousMonoidHom.ext
      intro w
      change r' (b (s w)) = e (r (s w))
      rw [h₁]
      exact hClosed w
    · intro z
      change (primaryQuotientPair p A' (r' (b z))).1 = (primaryQuotientPair p A' (e (r z))).1
      rw [hr', h₂, hp, hPrimary, hr]
  exact DFunLike.congr_fun hNat

end AnabelianGeometry.WeightFiltration
