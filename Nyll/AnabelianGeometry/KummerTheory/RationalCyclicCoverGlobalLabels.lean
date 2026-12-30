module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.SchemeTheory.ProjectiveSpace.CrossRatioSeparation
public import Nyll.AnabelianGeometry.KummerTheory.CyclicBoundaryLabelAssembly

/-! # The global comparison of native cyclic-cover boundary coordinates -/

public section

noncomputable section

open AnabelianGeometry.ProjectiveLine

namespace AnabelianGeometry.KummerTheory

private theorem cyclicCrossRatio_zero {K : Type} [Field K]
    (a b c : Projectivization K (K × K)) : crossRatio a b c a = 0 := by
  have h : bracket a.rep a.rep = 0 := by unfold bracket; ring
  change homogeneousCrossRatio a.rep b.rep c.rep a.rep = 0
  simp only [homogeneousCrossRatio, h, zero_mul, zero_div]

private theorem cyclicCrossRatio_one {K : Type} [Field K]
    (a b c : Projectivization K (K × K)) (ha : c ≠ a) (hb : c ≠ b) :
    crossRatio a b c c = 1 := by
  have ha' : bracket c.rep a.rep ≠ 0 := fun h => ha ((bracket_rep_eq_zero_iff c a).mp h)
  have hb' : bracket c.rep b.rep ≠ 0 := fun h => hb ((bracket_rep_eq_zero_iff c b).mp h)
  change homogeneousCrossRatio a.rep b.rep c.rep c.rep = 1
  rw [homogeneousCrossRatio, mul_comm (bracket c.rep a.rep), div_self (mul_ne_zero hb' ha')]

/-- The single global matching on the actual finite coordinate labels is
assembled from the native extending-place fibers over the original base
punctures. Its base powers, zero, infinite label, and deck orbit above one
are retained in the conclusion. -/
theorem exists_rationalConfiguration_cyclicCoverLabels
    (k L : Type) [Field k] [Field L] [Algebra k L]
    (s t : Finset (Projectivization k (k × k))) (τ : s ≃ t)
    (a b c : s) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (m : ℕ+) (u : ℕ) (E₁ E₂ : Finset L) :
    let I := {x : s // x ≠ b}
    let c_ref : I := ⟨c, hcb⟩
    let f₁ : I → L := fun d => algebraMap k L (crossRatio a.val b.val c.val d.val.val)
    let f₂ : I → L := fun d => algebraMap k L
      (crossRatio (τ a).val (τ b).val (τ c).val (τ d.val).val)
    ∀ (hmem₁ : ∀ i (z : L), z ^ (m : ℕ) = f₁ i → z ∈ E₁)
      (_hmem₂ : ∀ i (z : L), z ^ (m : ℕ) = f₂ i → z ∈ E₂)
      (_ : ∀ z : E₁, ∃ i, z.val ^ (m : ℕ) = f₁ i)
      (_ : ∀ z : E₂, ∃ i, z.val ^ (m : ℕ) = f₂ i)
      (_ : ∀ i, ∃ z : L, z ^ (m : ℕ) = f₁ i)
      (e : ∀ i, {z : L // z ^ (m : ℕ) = f₁ i} ≃ {z : L // z ^ (m : ℕ) = f₂ i}),
      (∀ (z o : {z : L // z ^ (m : ℕ) = f₁ c_ref}),
        z.val ^ (m : ℕ) = 1 → o.val = 1 →
          (e c_ref z).val = z.val ^ u * (e c_ref o).val) →
      ∃ (H : E₁ ≃ E₂) (o : E₁),
        (∀ (i : I) (r : L) (hr : r ^ (m : ℕ) = f₁ i),
          (H ⟨r, hmem₁ i r hr⟩).val = (e i ⟨r, hr⟩).val) ∧
        o.val = 1 ∧ (H o).val ^ (m : ℕ) = 1 ∧
        (∀ z : L, z ^ (m : ℕ) = 1 → z ∈ E₁) ∧
        (∀ z : E₁, z.val = 0 → (H z).val = 0) ∧
        (∀ z : E₁, z.val ^ (m : ℕ) = 1 → (H z).val = z.val ^ u * (H o).val) ∧
        (∀ d : s, d ≠ b → ∃ z : E₁,
          z.val ^ (m : ℕ) = algebraMap k L (crossRatio a.val b.val c.val d.val) ∧
          (H z).val ^ (m : ℕ) = algebraMap k L
            (crossRatio (τ a).val (τ b).val (τ c).val (τ d).val)) ∧
        ∃ HInf : Option E₁ ≃ Option E₂, HInf none = none ∧
          ∀ z : E₁, HInf (some z) = some (H z) := by
  intro I c_ref f₁ f₂ hmem₁ hmem₂ hroot₁ hroot₂ hex e hdeck
  have hf₁ : Function.Injective f₁ := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact eq_of_crossRatio_eq_of_ne a.val b.val c.val x.val.val y.val.val
      (Subtype.val_injective.ne hab.symm) (Subtype.val_injective.ne hca)
      (Subtype.val_injective.ne hcb) (Subtype.val_injective.ne x.property)
      (Subtype.val_injective.ne y.property) ((algebraMap k L).injective h)
  have hf₂ : Function.Injective f₂ := by
    intro x y h
    apply Subtype.ext
    apply τ.injective
    apply Subtype.ext
    exact eq_of_crossRatio_eq_of_ne (τ a).val (τ b).val (τ c).val (τ x.val).val (τ y.val).val
      (Subtype.val_injective.ne (τ.injective.ne hab.symm))
      (Subtype.val_injective.ne (τ.injective.ne hca))
      (Subtype.val_injective.ne (τ.injective.ne hcb))
      (Subtype.val_injective.ne (τ.injective.ne x.property))
      (Subtype.val_injective.ne (τ.injective.ne y.property)) ((algebraMap k L).injective h)
  obtain ⟨H, hH⟩ := exists_cyclicBoundaryLabelEquiv (m : ℕ) E₁ E₂
    ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ (Equiv.refl I) hmem₁ hmem₂ hroot₁ hroot₂ e
  have hvalue (i : I) (z : L) (hz : z ^ (m : ℕ) = f₁ i) :
      (H ⟨z, hmem₁ i z hz⟩).val = (e i ⟨z, hz⟩).val := congrArg Subtype.val (hH i z hz)
  have hpower (i : I) (z : L) (hz : z ^ (m : ℕ) = f₁ i) :
      (H ⟨z, hmem₁ i z hz⟩).val ^ (m : ℕ) = f₂ i :=
    (congrArg (· ^ (m : ℕ)) (hvalue i z hz)).trans (e i ⟨z, hz⟩).property
  have href₁ : f₁ c_ref = 1 :=
    (congrArg (algebraMap k L) (cyclicCrossRatio_one a.val b.val c.val
      (Subtype.val_injective.ne hca) (Subtype.val_injective.ne hcb))).trans (map_one _)
  have href₂ : f₂ c_ref = 1 :=
    (congrArg (algebraMap k L) (cyclicCrossRatio_one (τ a).val (τ b).val (τ c).val
      (Subtype.val_injective.ne (τ.injective.ne hca))
      (Subtype.val_injective.ne (τ.injective.ne hcb)))).trans (map_one _)
  let r₀ : {z : L // z ^ (m : ℕ) = f₁ c_ref} := ⟨1, (one_pow _).trans href₁.symm⟩
  let o : E₁ := ⟨1, hmem₁ c_ref 1 r₀.property⟩
  refine ⟨H, o, hvalue, rfl, (hpower c_ref 1 r₀.property).trans href₂,
    fun z hz => hmem₁ c_ref z (hz.trans href₁.symm), ?_, ?_, ?_,
    exists_cyclicBoundaryLabelEquiv_with_infinity E₁ E₂ H⟩
  · intro z hz
    let a_ref : I := ⟨a, hab⟩
    have ha₁ : f₁ a_ref = 0 :=
      (congrArg (algebraMap k L) (cyclicCrossRatio_zero a.val b.val c.val)).trans (map_zero _)
    have ha₂ : f₂ a_ref = 0 :=
      (congrArg (algebraMap k L) (cyclicCrossRatio_zero (τ a).val (τ b).val (τ c).val)).trans
        (map_zero _)
    have hz' : z.val ^ (m : ℕ) = f₁ a_ref := by rw [hz, zero_pow m.ne_zero, ha₁]
    have htarget : (H z).val ^ (m : ℕ) = 0 := (hpower a_ref z.val hz').trans ha₂
    exact (pow_eq_zero_iff m.ne_zero).mp htarget
  · intro z hz
    have hz' := hz.trans href₁.symm
    exact (hvalue c_ref z.val hz').trans
      ((hdeck ⟨z.val, hz'⟩ r₀ hz rfl).trans
        (congrArg (fun q : L => z.val ^ u * q) (hvalue c_ref 1 r₀.property).symm))
  · intro d hd
    let i : I := ⟨d, hd⟩
    obtain ⟨z, hz⟩ := hex i
    exact ⟨⟨z, hmem₁ i z hz⟩, hz, hpower i z hz⟩

end AnabelianGeometry.KummerTheory
