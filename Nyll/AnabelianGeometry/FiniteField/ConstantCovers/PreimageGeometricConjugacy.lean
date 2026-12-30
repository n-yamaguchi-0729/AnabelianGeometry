/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionRestrictionTransport
public import Nyll.ProCGroups.Abelian.FirstCoverCovariance
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Mathlib.Algebra.Group.Subgroup.Map

/-! # Restricting geometric conjugacy and first abelianizations to constant covers -/

public section

noncomputable section

open ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe u v w z

section Conjugacy

variable {P : Type u} {Q : Type v} {Γ : Type w} {S : Type z}
  [Group P] [Group Q] [Group Γ] [Group S]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace Γ] [TopologicalSpace S]
  {ρ : P →ₜ* Γ} {ρ' : Q →ₜ* Γ}
  (e f : P ≃ₜ* Q) (he : ∀ x, ρ' (e x) = ρ x) (hf : ∀ x, ρ' (f x) = ρ x)
  (G : OpenSubgroup Γ) (φ : S ≃ₜ* arithmeticPreimage ρ G)

local notation "H" => arithmeticPreimage ρ G
local notation "K" => arithmeticPreimage ρ' G

/-- The stabilizer of the lifted point is compared by its actual map to the
original group. A geometric conjugator lies in every arithmetic preimage. -/
theorem arithmeticPreimageEquiv_conjugate_of_intersection
    (D : Subgroup P) (W : Subgroup S)
    (hW : W.map ((H).toSubgroup.subtype.comp φ.toMonoidHom) = D ⊓ (H).toSubgroup)
    (b : ρ'.toMonoidHom.ker)
    (hb : (D.map e.toMonoidHom).map (MulAut.conj b.val).toMonoidHom = D.map f.toMonoidHom) :
    ∃ u : K,
      (W.map (φ.trans (arithmeticPreimageEquiv e he G)).toMonoidHom).map
          (MulAut.conj u).toMonoidHom =
        W.map (φ.trans (arithmeticPreimageEquiv f hf G)).toMonoidHom := by
  let u : K := ⟨b.val, by
    change ρ' b.val ∈ G
    rw [show ρ' b.val = 1 from b.property]
    exact G.one_mem⟩
  have hmap (g : P ≃ₜ* Q) (hg : ∀ x, ρ' (g x) = ρ x) :
      (W.map (φ.trans (arithmeticPreimageEquiv g hg G)).toMonoidHom).map (K).toSubgroup.subtype =
        D.map g.toMonoidHom ⊓ (K).toSubgroup := by
    have hHK : (H).toSubgroup.map g.toMonoidHom = (K).toSubgroup := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        change ρ' (g x) ∈ G
        rw [hg]
        exact hx
      · intro hy
        refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
        change ρ (g.symm y) ∈ G
        rw [← hg, g.apply_symm_apply]
        exact hy
    rw [Subgroup.map_map]
    change W.map (g.toMonoidHom.comp ((H).toSubgroup.subtype.comp φ.toMonoidHom)) = _
    rw [← Subgroup.map_map, hW, Subgroup.map_inf _ _ _ g.injective, hHK]
  have hu (B : Subgroup K) :
      (B.map (MulAut.conj u).toMonoidHom).map (K).toSubgroup.subtype =
        (B.map (K).toSubgroup.subtype).map (MulAut.conj b.val).toMonoidHom := by
    rw [Subgroup.map_map, Subgroup.map_map]
    rfl
  have hK := Subgroup.mem_normalizer_iff_map_conj_eq.mp
    ((K).toSubgroup.le_normalizer u.property)
  refine ⟨u, ?_⟩
  apply Subgroup.map_injective (show Function.Injective (K).toSubgroup.subtype from
    Subtype.coe_injective)
  rw [hu, hmap e he, hmap f hf, Subgroup.map_inf _ _ _ (MulAut.conj b.val).injective, hb]
  exact congrArg (fun B => D.map f.toMonoidHom ⊓ B) hK

end Conjugacy

/-- On arithmetic preimages the topological group structure is inherited
from the underlying subgroup. -/
theorem arithmeticOpenSubgroup_topologicalGroup
    {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] (U : OpenSubgroup P) :
    IsTopologicalGroup U :=
  inferInstanceAs (IsTopologicalGroup U.toSubgroup)

attribute [local instance] arithmeticOpenSubgroup_topologicalGroup

section Abelianization

variable {P Q : Type u} {Γ : Type v}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) (π' : Q →ₜ* Γ)
  [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
  (e f : ArithmeticFirstQuotient π.toMonoidHom.ker ≃ₜ*
    ArithmeticFirstQuotient π'.toMonoidHom.ker)
  (he : ∀ z, arithmeticFirstProjection π' (e z) = arithmeticFirstProjection π z)
  (hf : ∀ z, arithmeticFirstProjection π' (f z) = arithmeticFirstProjection π z)

/-- Equality of the abelianized restrictions to the literal preimages of the
constant subgroup gives the original arithmetic cover comparison. -/
theorem originalCoverAbelian_eq_of_arithmeticPreimage_eq
    (U : OpenNormalSubgroup Γ)
    (hab : TopologicalAbelianization.congr (arithmeticPreimageEquiv e he U.toOpenSubgroup) =
      TopologicalAbelianization.congr (arithmeticPreimageEquiv f hf U.toOpenSubgroup)) :
    arithmeticPreimageCoverAbelianEquivOfFirst π π' e he U =
      arithmeticPreimageCoverAbelianEquivOfFirst π π' f hf U := by
  let H := arithmeticPreimage (arithmeticFirstProjection π) U.toOpenSubgroup
  let K := arithmeticPreimage (arithmeticFirstProjection π') U.toOpenSubgroup
  have hψ (y : K) : y.val ∈ arithmeticPreimageFirstCover π' U :=
    (mem_arithmeticPreimageFirstCover π' U y.val).mpr y.property
  let ψ : K →ₜ* (arithmeticPreimageFirstCover π' U).toSubgroup :=
    { toFun := fun y => ⟨y.val, hψ y⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk hψ }
  have h : TopologicalAbelianization.congr (arithmeticPreimageFirstCoverEquiv π π' e he U) =
      TopologicalAbelianization.congr (arithmeticPreimageFirstCoverEquiv π π' f hf U) := by
    apply ContinuousMulEquiv.ext
    intro z
    obtain ⟨g, rfl⟩ :=
      TopologicalAbelianization.surjective_mk (arithmeticPreimageFirstCover π U).toSubgroup z
    let x : H := ⟨g.val, (mem_arithmeticPreimageFirstCover π U g.val).mp g.property⟩
    exact congrArg (TopologicalAbelianization.map ψ)
      (DFunLike.congr_fun hab (TopologicalAbelianization.mk H x))
  unfold arithmeticPreimageCoverAbelianEquivOfFirst
  rw [h]

end Abelianization

end AnabelianGeometry.FiniteField.ArithmeticSection
