/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Monodromy.Arithmetic
public import Nyll.ModuliOfCurves.Belyi.Centralizer
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceBasePointComparison

/-!
# A point-independent criterion for faithfulness of geometric outer monodromy
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Belyi

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.ContinuousAut

universe u
variable {k L : Type u} [Field k] [Field L] [Algebra k L] [IsSepClosure k L]
  {X : Scheme.{u}} {Ω Λ : Type u} [Field Ω] [Field Λ]

/-- The centralizer condition is independent of the geometric point
and of the chosen comparison with the absolute Galois group. -/
theorem centralizer_change_point [IsSepClosed Ω] [IsSepClosed Λ]
    (f : X ⟶ Spec (.of k)) (x : Spec (.of Ω) ⟶ X)
    (y : Spec (.of Λ) ⟶ X) (s : fiber x ≅ fiber y) :
    let D := (arithmeticFundamentalGroupHom k L f x).toMonoidHom.ker
    let E := (arithmeticFundamentalGroupHom k L f y).toMonoidHom.ker
    Subgroup.centralizer (D : Set _) ≤ D → Subgroup.centralizer (E : Set _) ≤ E := by
  intro D E
  apply centralizer_transport D E s.conjAut
  intro a
  unfold D E
  rw [arithmeticFundamentalGroupHom_ker, arithmeticFundamentalGroupHom_ker,
    MonoidHom.mem_ker, MonoidHom.mem_ker]
  change fundamentalGroupHom f x a = 1 ↔ fundamentalGroupHom f y (s.conjAut a) = 1
  rw [← fundamentalGroupHom_conjAut f x y s a, map_eq_one_iff _ (Iso.conjAut _).injective]

variable [CompactSpace X] [QuasiSeparatedSpace X]

/-- A self-centralizing geometric kernel at one point suffices to detect
every nonidentity Galois element at any geometric point upstairs. -/
theorem injective_of_centralizer [IsSepClosed Ω] [IsSepClosed Λ] (f : X ⟶ Spec (.of k))
    [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
    (x : Spec (.of Ω) ⟶ X)
    (hz : let D := (arithmeticFundamentalGroupHom k L f x).toMonoidHom.ker
          Subgroup.centralizer (D : Set _) ≤ D)
    (y : Spec (.of Λ) ⟶ Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f) :
    Function.Injective (Monodromy.geometricOuterAction k L X f y) := by
  let : ConnectedSpace X := connectedSpace_of_connected_constantField k L f
  let z := y ≫ Limits.pullback.snd _ f
  let π := arithmeticFundamentalGroupHom k L f z
  let D := π.toMonoidHom.ker
  have hc : Subgroup.centralizer (D : Set _) ≤ D :=
    centralizer_change_point (L := L) f x z (nonempty_fiber_iso x z).some hz
  apply (injective_iff_map_eq_one _).mpr
  intro σ hσ
  obtain ⟨g, rfl⟩ := (arithmetic_exactSequence_of_isSepClosure k L X f y).2.1 σ
  rw [Monodromy.geometricOuterAction_lift] at hσ
  let e := geometricFundamentalGroupKernelEquiv k L X f y
  have hm : normalConjugation D g ∈ innerSubgroup D := by
    apply (QuotientGroup.eq_one_iff _).mp
    apply (outerCongr e.symm).injective
    rw [map_one]
    exact hσ
  exact mem_of_inner D hc g hm

end Nyll.ModuliOfCurves.Belyi
