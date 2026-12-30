/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Detection.OpenGroup
public import Nyll.NeukirchUchida.Horizontal.GeometricTests
public import Nyll.NeukirchUchida.KummerMap.Relation

/-! # Restricting an isomorphism to finite levels and descending kernel inclusions -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField Detection KummerMap

theorem kernel_of_open_level {G Ω : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    (f : G →* Gal(Ω/ℚ)) (hf : Continuous f) (ho : IsOpen (Set.range f))
    (N : Subgroup G) [N.Normal] (U : OpenSubgroup G)
    (h : ∀ g ∈ N, g ∈ U → f g = 1) : N ≤ f.ker := by
  classical
  by_contra hn
  obtain ⟨_, he⟩ := independent_arithmetic_tests f N hf ho hn
  let Q := G ⧸ U.toSubgroup
  let m := Nat.card Q + 1
  obtain ⟨z, -, hz⟩ := he m
  choose g _ hg ht using hz
  have hi : Function.Injective (fun i ↦ (g i : Q)) := by
    intro i j hij
    have h' : f (g i) = f (g j) := by
      have e := h _ (N.mul_mem (N.inv_mem (hg i)) (hg j)) (QuotientGroup.eq.mp hij)
      rwa [map_mul, map_inv, inv_mul_eq_one] at e
    by_contra hne
    exact (ht i i).mp (by rw [h']; exact (ht j i).mpr hne) rfl
  have hb := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_fin] at hb
  exact Nat.not_succ_le_self _ hb

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsGalois K A] [IsGalois L B]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (H : OpenSubgroup Gal(A/K))

/-- The induced isomorphism between the two absolute Galois groups at an open level. -/
def levelIso : Gal(A/fixedField H.toSubgroup) ≃ₜ* Gal(B/imageFixedField φ H) := by
  let T := target φ H
  let u := H.toSubgroup.equivMapOfInjective φ.toMulEquiv.toMonoidHom φ.injective
  have hc : Continuous u.toEquiv := (φ.continuous.comp continuous_subtypeVal).subtype_mk _
  have : CompactSpace H.toSubgroup := isCompact_iff_compactSpace.mp H.isClosed.isCompact
  let e : H ≃ₜ* T := ⟨u, hc, hc.homeoOfEquivCompactToT2.continuous_invFun⟩
  exact ((openGroupEquiv H).trans e).trans (openGroupEquiv T).symm

theorem levelIso_apply (g : Gal(A/fixedField H.toSubgroup)) (x : B) :
    levelIso φ H g x = φ (openGroupEquiv H g).val x := by
  change (openGroupEquiv (target φ H) (levelIso φ H g)).val x = _
  unfold levelIso
  rfl

end Nyll.NeukirchUchida.Horizontal
