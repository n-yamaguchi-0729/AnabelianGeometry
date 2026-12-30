/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Subextension

/-! # Restriction of upper ramification to matched quotients -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration
open GaloisLevel IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsGalois K A] [IsGalois L B]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {D : FiniteGaloisIntermediateField K A} {C : FiniteGaloisIntermediateField L B}

variable {X : FiniteGaloisIntermediateField K A} {Y : FiniteGaloisIntermediateField L B}

local notation "res" => intermediateFieldRestrictNormalHom

omit [IsGalois K A] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem restrict_trans (h : X ≤ D) (g : Gal(A/K)) :
    res X.toIntermediateField D.toIntermediateField h (g.restrictNormal D) =
      g.restrictNormal X := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  exact (intermediateFieldRestrictNormalHom_apply_val _ _ h _ x).trans
    ((g.restrictNormal_commutes D (inclusion h x)).trans (g.restrictNormal_commutes X x).symm)

omit [IsGalois K A] in
private theorem upper_restrict (h : X ≤ D) (t : ℝ) :
    (localUpperRamificationGroup K D t).map
        (res X.toIntermediateField D.toIntermediateField h) =
      localUpperRamificationGroup K X t := by
  let : Algebra X D := (inclusion h).toRingHom.toAlgebra
  have : IsScalarTower K X D := IsScalarTower.of_algebraMap_eq' rfl
  exact localUpperRamificationGroup_map_restrictNormalHom K X D t

/-- Preservation of upper ramification on a single finite quotient gives
it on all corresponding smaller quotients. -/
theorem UpperAt.restrict {m : Matches φ D C} (h : UpperAt m) (m' : Matches φ X Y)
    (hx : X ≤ D) (hy : Y ≤ C) : UpperAt m' := by
  let p := res X.toIntermediateField D.toIntermediateField hx
  let q := res Y.toIntermediateField C.toIntermediateField hy
  have he : m'.equiv.toMonoidHom.comp p = q.comp m.equiv.toMonoidHom := by
    apply MonoidHom.ext
    intro g
    obtain ⟨a, rfl⟩ := (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := D) A) g
    change m'.equiv (p (a.restrictNormal D)) =
      q (m.equiv (AlgEquiv.restrictNormalHom D a))
    rw [m.equiv_restrict]
    change m'.equiv (p (a.restrictNormal D)) = q ((φ a).restrictNormal C)
    unfold p q
    rw [restrict_trans, restrict_trans]
    exact m'.equiv_restrict a
  intro t
  rw [← upper_restrict hx, ← upper_restrict hy, ← h t, Subgroup.map_map, Subgroup.map_map]
  exact congrArg (fun k ↦ (localUpperRamificationGroup K D t).map k) he

end Nyll.NeukirchUchida.Local
