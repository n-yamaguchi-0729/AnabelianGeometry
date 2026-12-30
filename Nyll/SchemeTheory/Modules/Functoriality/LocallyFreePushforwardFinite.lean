/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.Modules.Functoriality.LocallyFreePushforwardPullback
public import Nyll.SchemeTheory.Modules.Quasicoherent.IsoFromTildeGammaPushforward
public import Nyll.SchemeTheory.Modules.Quasicoherent.LocallyFreeTilde
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Finrank
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Sheaf
import StacksFrontier.AlgebraicGeometry.AffinePushforward.Basic

/-! # Constant rank of a finite flat direct image

Use the Stacks rank criterion on the direct image of the structure
sheaf. After restricting to a trivializing chart the two direct images
are isomorphic, so their local models coincide.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_isLocallyFreeOfRank_pushforward_of_isFinite_of_flat_of_locallyTrivialOver
namespace Ws31X1

/-- Transport a selected unit trivialization through restriction to a subopen. -/
def restrictTriv {Z : Scheme.{u}} {N : Z.Modules} {U₀ U : Z.Opens} (h : U ≤ U₀)
    (e : (pullback U₀.ι).obj N ≅ 𝟙_ U₀.toScheme.Modules) :
    (pullback U.ι).obj N ≅ 𝟙_ U.toScheme.Modules := by
  let j := Z.homOfLE h
  let i := (restrictFunctorIsoPullback U₀.ι).app N ≪≫ e
  let comp := (restrictFunctorComp j U₀.ι).symm ≪≫ restrictFunctorCongr (Z.homOfLE_ι h)
  exact (restrictFunctorIsoPullback U.ι).symm.app N ≪≫ comp.symm.app N ≪≫
    (restrictFunctor j).mapIso i ≪≫ restrictUnitIso j

end Ws31X1
end Scheme_Modules_isLocallyFreeOfRank_pushforward_of_isFinite_of_flat_of_locallyTrivialOver
end AlgebraicCurves.Geometry.Sheaves.Proofs

namespace AlgebraicGeometry.Scheme.Modules

theorem IsLocallyFreeOfRank.of_stacks {T : Scheme.{u}} {M : T.Modules} {n : ℕ}
    (h : IsFiniteLocallyFreeOfRank M n) : IsLocallyFreeOfRank n M := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hx, iso⟩ := h x
  exact ⟨U, hx, iso.map fun b => (restrictFunctorIsoPullback U.ι).symm.app M ≪≫ b⟩

theorem isLocallyFreeOfRank_pushforward_of_isFinite_of_flat_of_locallyTrivialOver
    {Z T : Scheme.{u}} (q : Z ⟶ T) [IsFinite q] [Flat q] [LocallyOfFinitePresentation q] (n : ℕ)
    (hn : ∀ t : T, q.finrank t = n) (N : Z.Modules)
    (hN : ∀ t : T, ∃ W : T.Opens, t ∈ W ∧
      Nonempty ((Scheme.Modules.pullback (q ⁻¹ᵁ W).ι).obj N ≅ 𝟙_ (↑(q ⁻¹ᵁ W) :
        Scheme.{u}).Modules)) :
    Scheme.Modules.IsLocallyFreeOfRank n ((Scheme.Modules.pushforward q).obj N) := by
  have rank := (Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq q n).mpr hn
  have unit : IsFiniteLocallyFreeOfRank ((pushforward q).obj (𝟙_ Z.Modules)) n :=
    (isFiniteLocallyFreeOfRank_iff _ n).mpr rank.toIsFiniteLocallyFreeOfRank
  apply IsLocallyFreeOfRank.of_forall_exists_opens
  intro t
  obtain ⟨W, ht, ⟨triv⟩⟩ := hN t
  let g := q ∣_ W
  let trivial := (restrictFunctorIsoPullback (q ⁻¹ᵁ W).ι).app N ≪≫ triv
  let compare := (Stacks.Morphisms.pushforwardStructureSheafRestrictIso q W) ≪≫
    (pushforward g).mapIso trivial.symm ≪≫
    (Stacks.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso q W).symm.app N ≪≫
    (restrictFunctorIsoPullback W.ι).app ((pushforward q).obj N)
  exact ⟨W, ht, IsLocallyFreeOfRank.of_iso compare
    (IsLocallyFreeOfRank.of_stacks (unit.restrict W.ι))⟩

end AlgebraicGeometry.Scheme.Modules
