/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.SurjectiveBaseChangeDescent
import Nyll.EtaleFundamentalGroups.GaloisCovers.PullbackComponent

/-!
# The original deck group after connected surjective base change

If a Galois cover stays connected after surjective base change, the actual
pullback map on automorphisms is bijective and the new cover is Galois.
This preserves abelianity without replacing the cover by a Galois closure.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry

namespace EtaleFundamentalGroups

universe u

/-- Connected dominant base change preserves a Galois cover and its
original deck group through the actual pullback map. -/
theorem isGalois_pullback_and_bijective_mapAut_of_dominant
    {S T : Scheme.{u}} [ConnectedSpace S] [ConnectedSpace T]
    (j : T ⟶ S) [IsDominant j] (Y : FiniteEtale S) [IsGalois Y]
    [IsConnected ((FiniteEtale.pullback j).obj Y)] :
    IsGalois ((FiniteEtale.pullback j).obj Y) ∧
      Function.Bijective ((FiniteEtale.pullback j).mapAut Y) := by
  let F := FiniteEtale.pullback j
  let P := F.obj Y
  let t : T := Classical.choice (inferInstance : Nonempty T)
  let Ω := AlgebraicClosure (T.residueField t)
  let ξ : Spec (.of Ω) ⟶ T :=
    Spec.map (CommRingCat.ofHom (algebraMap (T.residueField t) Ω)) ≫
      T.fromSpecResidueField t
  let z : (FiniteEtale.fiber ξ).obj P := Classical.choice inferInstance
  have hP : IsGalois P := FiniteEtale.isGalois_of_mono_pullback j ξ Y P (𝟙 P) z
  have criterion := isGalois_iff_surjective_mapAut_of_dominant_pullback j Y ξ
  exact ⟨hP, mapAut_injective_of_dominant_pullback j Y, criterion.mp inferInstance⟩

/-- Connected surjective base change preserves a Galois cover and its
original deck group through the actual pullback map. -/
theorem isGalois_pullback_and_bijective_mapAut_of_isConnected
    {S T : Scheme.{u}} [ConnectedSpace S] [ConnectedSpace T]
    (j : T ⟶ S) [Surjective j] (Y : FiniteEtale S) [IsGalois Y]
    [IsConnected ((FiniteEtale.pullback j).obj Y)] :
    IsGalois ((FiniteEtale.pullback j).obj Y) ∧
      Function.Bijective ((FiniteEtale.pullback j).mapAut Y) :=
  isGalois_pullback_and_bijective_mapAut_of_dominant j Y

/-- The same actual pullback preserves an abelian deck group when the
cover remains connected. -/
theorem isMulCommutative_aut_pullback_of_isConnected
    {S T : Scheme.{u}} [ConnectedSpace S] [ConnectedSpace T]
    (j : T ⟶ S) [Surjective j] (Y : FiniteEtale S) [IsGalois Y]
    [IsMulCommutative (Aut Y)] [IsConnected ((FiniteEtale.pullback j).obj Y)] :
    IsMulCommutative (Aut ((FiniteEtale.pullback j).obj Y)) := by
  let f := (FiniteEtale.pullback j).mapAut Y
  have hsurj : Function.Surjective f :=
    (isGalois_pullback_and_bijective_mapAut_of_isConnected j Y).2.2
  exact .of_comm fun σ τ => by
    obtain ⟨a, rfl⟩ := hsurj σ
    obtain ⟨b, rfl⟩ := hsurj τ
    rw [← f.map_mul, ← f.map_mul, mul_comm' a b]

end EtaleFundamentalGroups
