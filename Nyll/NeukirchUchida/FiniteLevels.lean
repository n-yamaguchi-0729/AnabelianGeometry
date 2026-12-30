/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.ClosedExtension
public import Nyll.NeukirchUchida.Generated
public import Nyll.NeukirchUchida.LevelTransport
public import Nyll.NeukirchUchida.RadicalComparison
public import Nyll.NeukirchUchida.RadicalUnits
public import Nyll.NeukirchUchida.Reduction

/-!
# Independent choices of finite-level reconstructions

Compatibility on restrictions and on translates follows from the action on
radicals. No choice at one level constrains the witnesses at another level.
-/

public section

namespace Nyll.NeukirchUchida

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L] [Algebra.EssFiniteType ℚ K]
    [IsAlgClosure K A] [IsAlgClosure L B] (φ : Gal(A/K) ≃ₜ* Gal(B/L))

/-- Isomorphisms matching radicals respect all translated inclusions of finite levels. -/
theorem level_naturality
    (f : ∀ H : OpenSubgroup Gal(A/K), imageFixedField φ H →+* fixedField H.toSubgroup)
    (hf : ∀ H (x : imageFixedField φ H), RadicalMatch φ H x (f H x))
    {H J : OpenSubgroup Gal(A/K)} (g : Gal(A/K)) (h : ∀ t ∈ H, g⁻¹ * t * g ∈ J)
    (x : imageFixedField φ J) (y : imageFixedField φ H) (hxy : φ g x = y) :
    g (f J x) = f H y := by
  let F := fixedField H.toSubgroup
  have : FiniteDimensional K F := finiteDimensional_fixedField_of_isOpen _ H.isOpen
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.EssFiniteType ℚ F := Algebra.EssFiniteType.comp ℚ K F
  let t : imageFixedField φ J →+* imageFixedField φ H :=
    levelMap _ _ (φ g) (conjugate_mem_map φ g h)
  let u := (levelMap H.toSubgroup J.toSubgroup g h).comp (f J)
  let v := (f H).comp t
  have huv : u = v := by
    apply eq_of_kummer
    intro z hz
    have ht : (t z : B) ≠ 0 :=
      fun he ↦ (map_ne_zero t).mpr hz (Subtype.ext he)
    exact RadicalMatch.compare (x := t z) (y := u z) (z := v z)
      ((hf J z).translate g h) (hf H (t z)) ht ((map_ne_zero u).mpr hz) ((map_ne_zero v).mpr hz)
  have hy : t x = y := Subtype.ext hxy
  change (u x : A) = _
  rw [huv]
  exact congrArg (fun z ↦ (f H z : A)) hy

omit [CharZero L] in
/-- Equivariance forces a field embedding of the closures to be surjective.
The image is algebraically closed and the extension above it is finitely generated. -/
theorem surjective_of_equivariant (e : B →+* A)
    (he : ∀ (g : Gal(A/K)) (x : B), e (φ g x) = g (e x)) : Function.Surjective e := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have := essFiniteType_of_equivariant φ e he
  have := algebraic_of_closed_finiteType e.fieldRange A
  refine (IsAlgClosed.ringHom_bijective_of_isIntegral e ?_).2
  exact RingHom.IsIntegral.trans e.rangeRestrictField (algebraMap e.fieldRange A)
    (RingHom.isIntegral_of_surjective _ e.rangeRestrictFieldEquiv.surjective)
    (algebraMap_isIntegral_iff.mpr inferInstance)

/-- Independent embeddings at finite levels suffice. Neither compatibility
nor surjectivity is required of the embeddings. -/
theorem realization_iff_levelEmbeddings :
    (∃! e : B ≃+* A, ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x))) ↔
      ∀ H : OpenSubgroup Gal(A/K),
        ∃ f : imageFixedField φ H →+* fixedField H.toSubgroup,
          ∀ x : imageFixedField φ H, RadicalMatch φ H x (f x) := by
  constructor
  · rintro ⟨e, he, -⟩ H
    exact ⟨(fixedFieldEquiv φ e he H.toSubgroup).toRingHom,
      radicalMatch_of_realization φ e he H⟩
  intro h
  choose f hf using h
  have res (H J) (hHJ : H ≤ J) (x : imageFixedField φ J) (y : imageFixedField φ H)
      (hxy : (x : B) = y) : (f J x : A) = f H y := by
    exact level_naturality φ f hf 1 (fun t ht ↦ by
      simpa only [inv_one, one_mul, mul_one] using hHJ ht) x y
      (by rw [map_one]; exact hxy)
  have act (J) (g : Gal(A/K)) (x y : imageFixedField φ J) (hxy : φ g x = y) :
      g (f J x) = f J y := by
    obtain ⟨H, hHJ, hg⟩ := exists_common_subgroup J g
    let z := inclusion (fixedField_le (Subgroup.map_mono (OpenSubgroup.toSubgroup_le.mpr hHJ))) y
    exact (level_naturality φ f hf g hg x z hxy).trans (res H J hHJ y z rfl).symm
  obtain ⟨e, ⟨-, he⟩, -⟩ := existsUnique_glueHom φ f res act
  let E := RingEquiv.ofBijective e ⟨e.injective, surjective_of_equivariant φ e he⟩
  have hE (g : Gal(A/K)) (x : B) : φ g x = E.symm (g (E x)) := E.eq_symm_apply.mpr (he g x)
  exact ⟨E, hE, fun _ he' ↦ realization_unique φ he' hE⟩

/-- The finite-level criterion stated using multiplicative groups and residues. -/
theorem realization_iff_unitData :
    (∃! e : B ≃+* A, ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x))) ↔
      ∀ H : OpenSubgroup Gal(A/K), UnitData φ H := by
  constructor
  · rintro ⟨e, he, -⟩ H
    exact unitData_of_equiv φ H (fixedFieldEquiv φ e he H.toSubgroup)
      (radicalMatch_of_realization φ e he H)
  exact fun h ↦ (realization_iff_levelEmbeddings φ).mpr fun H ↦ embedding_of_unitData φ H (h H)

/-- For two fields finitely generated over the rationals, the one-sided
multiplicative criterion also supplies all finite levels in the reverse direction. -/
theorem unitData_symm [Algebra.EssFiniteType ℚ L]
    (h : ∀ H, UnitData φ H) : ∀ J, UnitData φ.symm J := by
  obtain ⟨e, he, -⟩ := (realization_iff_unitData φ).mpr h
  have hi (g : Gal(B/L)) (x : A) : φ.symm g x = e (g (e.symm x)) := by
    obtain ⟨g, rfl⟩ := φ.surjective g
    rw [φ.symm_apply_apply, he, e.apply_symm_apply, e.apply_symm_apply]
  exact (realization_iff_unitData φ.symm).mp
    ⟨e.symm, hi, fun _ hf ↦ realization_unique φ.symm hf hi⟩

end Nyll.NeukirchUchida
