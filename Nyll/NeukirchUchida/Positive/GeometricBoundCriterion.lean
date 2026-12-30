/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.GeometricLevelAction
public import Nyll.NeukirchUchida.Positive.Rank.FiniteGeometricStabilizers

/-! # Realization from one-sided geometric degree bounds -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) A]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra.EssFiniteType (ZMod p) K] [Algebra.EssFiniteType (ZMod p) L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

local notation "P" => perfectClosure K A
local notation "Q" => perfectClosure L B
local notation "G" => IntermediateField.fixingSubgroup (constantExtension (ZMod p) K A)

private noncomputable def pointLevel (b : B) : OpenSubgroup Gal(A/P) := by
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have := closure_perfection L B
  let ψ := onPerfections φ
  exact ⟨(MulAction.stabilizer Gal(B/Q) b).comap ψ.toMulEquiv.toMonoidHom,
    (stabilizer_isOpen_of_isIntegral (K := Q) b).preimage ψ.continuous_toFun⟩

private theorem fixed_of_pointLevel {e : B ≃+* A} {b : B}
    (hb : GeometricLevelBound p φ e (pointLevel φ b))
    {g : Gal(A/K)} (hg : g ∈ G) (hh : φ g b = b) : g (e b) = e b := by
  have hx : b ∈ imageFixedField (onPerfections φ) (pointLevel φ b) := by
    apply (mem_fixedField_iff _ _).mpr
    rintro _ ⟨s, hs, rfl⟩
    exact hs
  exact hb.fixed_on_geometric ⟨_, hx⟩ hg hh

variable [Infinite K] [Infinite L]

/-- For a specified closure isomorphism it suffices to test geometric
projection degrees at all open levels. This determines the original
arithmetic action without replacing the closure isomorphism. -/
theorem realization_iff_geometric_bounds (e : B ≃+* A) :
    (∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∀ H : OpenSubgroup Gal(A/P), GeometricLevelBound p φ e H := by
  refine ⟨fun he H ↦ geometricLevelBound_of_realization p φ e H he, fun h ↦ ?_⟩
  have : IsScalarTower (ZMod p) K A := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  apply (realization_iff_stabilizers (ZMod p) φ e).mpr
  intro g b hb
  obtain ⟨s, hs⟩ := exists_finite_geometric_stabilizer_test (ZMod p) (ZMod p) φ b
  exact hs e.toRingHom (fun x _ _ hg hx ↦
    fixed_of_pointLevel p φ (h (pointLevel φ x)) hg hx) g hb

/-- For existence, the isomorphism used in the degree tests only needs
to be common to an arbitrary prescribed finite collection of levels. -/
theorem realization_iff_finite_geometric_bounds :
    (∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∀ s : Finset (OpenSubgroup Gal(A/P)), ∃ e : B ≃+* A,
        ∀ H ∈ s, GeometricLevelBound p φ e H := by
  classical
  refine ⟨fun ⟨e, he⟩ _ ↦ ⟨e, fun H _ ↦ geometricLevelBound_of_realization p φ e H he⟩, ?_⟩
  intro h
  have : IsScalarTower (ZMod p) K A := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  apply (realization_iff_finite_geometric (ZMod p) (ZMod p) φ).mpr
  intro s
  obtain ⟨e, he⟩ := h (s.image (pointLevel φ))
  exact ⟨e, fun b hb _ hg hh ↦ fixed_of_pointLevel p φ
    (he _ (Finset.mem_image_of_mem _ hb)) hg hh⟩

end Nyll.NeukirchUchida.Positive
