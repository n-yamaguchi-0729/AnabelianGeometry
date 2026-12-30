/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Detection.Place
public import Nyll.NeukirchUchida.ArithmeticPlaces.NumberField

/-!
# Transport of local groups between open subgroups of the rational group

Take a small normal neighbourhood at which the source and target
coefficient actions are trivial. Once a nontrivial normal subgroup of
the source decomposition group is located, its normalizer locates the
whole decomposition group.
-/

@[expose] public section

open Topology Filter NumberField Ideal MulAction
open scoped Pointwise

namespace Nyll.NeukirchUchida.Detection

variable {H G : Type*} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]

/-- An open embedding identifies any subgroup with its image, including the topology. -/
theorem subgroup_image_equiv (f : H →* G) (hf : IsOpenEmbedding f) (U : Subgroup H) :
    Nonempty (U ≃ₜ* U.map f) := by
  let e := U.equivMapOfInjective f hf.injective
  refine ⟨⟨e, (hf.continuous.comp continuous_subtypeVal).subtype_mk _, ?_⟩⟩
  apply (hf.isInducing.comp IsInducing.subtypeVal).continuous_iff.mpr
  have h : (f ∘ Subtype.val) ∘ e.symm = (Subtype.val : U.map f → G) :=
    funext fun x ↦ congrArg Subtype.val (e.apply_symm_apply x)
  change Continuous ((f ∘ Subtype.val) ∘ e.symm)
  rw [h]
  exact continuous_subtypeVal

variable {A : Type*} [Field A] [CharZero A] [IsAlgClosure ℚ A]
    {p : ℕ} [Fact p.Prime]

private theorem locate_equiv (P : Ideal (𝓞 A)) [P.IsPrime] (hp : P.under ℤ ≠ ⊥)
    {D J B : Subgroup Gal(A/ℚ)} (hb : IsOpen (B : Set Gal(A/ℚ)))
    (h : FiniteDetection p B)
    (hd : D ≤ stabilizer Gal(A/ℚ) P) (hdc : IsClosed (D : Set Gal(A/ℚ)))
    (hj : J ≤ B) (hjc : IsClosed (J : Set Gal(A/ℚ))) (e : D ≃ₜ* J)
    (hr : LocalShape.Large p D) (hc : HasLocalClass p D) :
    ∃ Q : Ideal (𝓞 A), Q.IsPrime ∧ Q.under ℤ ≠ ⊥ ∧ absNorm (Q.under ℤ) = p ∧
      J ≠ ⊥ ∧ J ≤ stabilizer Gal(A/ℚ) Q := by
  obtain ⟨_, x, hx, hx'⟩ := LocalShape.large_stabilizer P hp D hdc hd hr
  have hx'' : InCore p (e x) :=
    InCore.map hx' e.toMonoidHom e.continuous e.surjective
  have hne : e x ≠ 1 := (map_ne_one_iff e e.injective).mpr hx
  obtain ⟨Q, hQ, hq, hle⟩ := (hc.transfer e.symm).locate hb h hjc hj ⟨_, hne, hx''⟩
  have hr' : LocalShape.Large p J := by
    obtain ⟨f, hf⟩ := hr
    exact ⟨f.comp ⟨e.symm.toMonoidHom, e.symm.continuous⟩, hf.comp e.symm.surjective⟩
  refine ⟨Q, hQ, hq, (LocalShape.large_stabilizer Q hq J hjc hle hr').1.symm, ?_, hle⟩
  exact fun he ↦ hne (Subtype.ext (Subgroup.mem_bot.mp
    (he ▸ (e x).property : (e x).val ∈ (⊥ : Subgroup Gal(A/ℚ)))))

/-- Local classes for the finite extensions obtained by shrinking the base,
together with local-global detection below the same base. -/
def LocalCriteria (A : Type*) [Field A] [CharZero A] (p : ℕ) : Prop :=
  ∃ B : OpenSubgroup Gal(A/ℚ), FiniteDetection p B.toSubgroup ∧
    ∀ (P : Ideal (𝓞 A)), P.IsPrime → absNorm (P.under ℤ) = p →
      ∀ U : OpenSubgroup Gal(A/ℚ), U ≤ B →
        let D := U.toSubgroup ⊓ stabilizer Gal(A/ℚ) P
        LocalShape.Large p D ∧ HasLocalClass p D

private theorem normalizes_inf (M : Subgroup G) (N : OpenNormalSubgroup G) {g : G}
    (hg : g ∈ M) : g ∈ Subgroup.normalizer (N.toSubgroup ⊓ M : Subgroup G) := by
  rw [Subgroup.mem_normalizer_iff]
  have hN : g ∈ Subgroup.normalizer N.toSubgroup := by rw [Subgroup.normalizer_eq_top]; trivial
  have hM : g ∈ Subgroup.normalizer M := M.le_normalizer hg
  exact fun x ↦ and_congr (Subgroup.mem_normalizer_iff.mp hN x)
    (Subgroup.mem_normalizer_iff.mp hM x)

variable [CompactSpace H]

/-- Transport into one decomposition group over the same rational prime. -/
theorem LocalCriteria.transport (hc : LocalCriteria A p)
    (i j : H →* Gal(A/ℚ)) (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (P : Ideal (𝓞 A)) [P.IsPrime] (hp : absNorm (P.under ℤ) = p) :
    ∃ Q : Ideal (𝓞 A), Q.IsPrime ∧ absNorm (Q.under ℤ) = p ∧
      ∀ x, i x ∈ stabilizer Gal(A/ℚ) P → j x ∈ stabilizer Gal(A/ℚ) Q := by
  obtain ⟨B, hB, h⟩ := hc
  have ho := B.isOpen.inter (hi.isOpenMap _ (B.isOpen.preimage hj.continuous))
  have he : (1 : Gal(A/ℚ)) ∈ (B : Set Gal(A/ℚ)) ∩ i '' (j ⁻¹' (B : Set Gal(A/ℚ))) :=
    ⟨B.one_mem, 1, by change j 1 ∈ B; rw [map_one]; exact B.one_mem, map_one _⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho he
  let D := N.toSubgroup ⊓ stabilizer Gal(A/ℚ) P
  let T := D.comap i
  let J := T.map j
  have hd : D ≤ i.range := by
    intro g hg
    obtain ⟨x, _, hx⟩ := (hN hg.1).2
    exact ⟨x, hx⟩
  have hjb : J ≤ B.toSubgroup := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, he⟩ := (hN hx.1).2
    exact hi.injective he ▸ (show j y ∈ B from hy)
  have hdc : IsClosed (D : Set Gal(A/ℚ)) := N.isClosed.inter (decomposition_closed P)
  have hjc : IsClosed (J : Set Gal(A/ℚ)) :=
    ((hdc.preimage hi.continuous).isCompact.image hj.continuous).isClosed
  have hte := subgroup_image_equiv i hi T
  rw [show T.map i = D from Subgroup.map_comap_eq_self hd] at hte
  obtain ⟨e⟩ := hte
  obtain ⟨f⟩ := subgroup_image_equiv j hj T
  obtain ⟨hr, hl⟩ := h P inferInstance hp N.toOpenSubgroup (fun _ hn ↦ (hN hn).1)
  have hp' : P.under ℤ ≠ ⊥ := absNorm_eq_zero_iff.not.mp (hp.symm ▸ (Fact.out : p.Prime).ne_zero)
  obtain ⟨Q, hQ, hq, hq', hne, hle⟩ := locate_equiv P hp' B.isOpen hB
    (show D ≤ stabilizer Gal(A/ℚ) P from inf_le_right) hdc hjb hjc (e.symm.trans f) hr hl
  refine ⟨Q, hQ, hq', fun x hx ↦ ?_⟩
  have hne' : Q ≠ ⊥ := fun he ↦ hq (by rw [he, under_bot])
  apply ArithmeticPlaces.normalizer_le_stabilizer ℚ hne' hne hle
  apply Subgroup.le_normalizer_map j
  exact ⟨x, Subgroup.le_normalizer_comap i (normalizes_inf _ N hx), rfl⟩

/-- The local conditions imply conjugacy for arbitrary open embeddings. -/
theorem conjugate_of_localCriteria (hc : ∀ p : ℕ, p.Prime → LocalCriteria A p)
    (i j : H →* Gal(A/ℚ)) (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j) :
    ∃ g : Gal(A/ℚ), ∀ x, j x = g * i x * g⁻¹ := by
  apply Splitting.conjugate_of_stabilizers i j hi.isOpenMap hj.isOpenMap
    hi.continuous hj.continuous hi.injective hj.injective
  filter_upwards [eventually_cofinite_ne (0 : ℕ)] with n hn x
  suffices aux : ∀ (i j : H →* Gal(A/ℚ)), IsOpenEmbedding i → IsOpenEmbedding j →
      ArithmeticPlaces.FixesPrimeAbove (i x) n → ArithmeticPlaces.FixesPrimeAbove (j x) n from
    ⟨aux i j hi hj, aux j i hj hi⟩
  rintro i j hi hj ⟨P, hP, hp, hx⟩
  have : NeZero P := ⟨fun h ↦ hn (by rw [← hp, h, show (0 : Ideal (𝓞 A)) = ⊥ from rfl,
    under_bot, absNorm_bot])⟩
  have hnp : n.Prime := hp ▸ Nat.absNorm_under_prime P
  have : Fact n.Prime := ⟨hnp⟩
  obtain ⟨Q, hQ, hq, h⟩ := (hc n hnp).transport i j hi hj P hp
  exact ⟨Q, hQ, hq, h x hx⟩

end Nyll.NeukirchUchida.Detection
