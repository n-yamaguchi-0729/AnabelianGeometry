/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Matched
public import Nyll.NeukirchUchida.Horizontal.InertiaTransport

/-!
# Residue values with unit representatives

At matched number field places one can take actual unit representatives
for the Kummer classes of every unit. The residue comparison at every
level uses the same map on algebraic constants.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing IntermediateField KummerMap

section

variable {F E : Type*} [Field F] [Field E]

/-- One unit representative is available at each exponent, and the indicated
residue agrees with it modulo powers. -/
def UnitValue (p : ∀ n : ℕ, n ≠ 0 → Classes n F)
    (σ : F →+* E) (V : ValuationSubring E) (z : ResidueField V) : Prop :=
  z ≠ 0 ∧ ∀ (n : ℕ) (hn : n ≠ 0), ∃ y : Fˣ, p n hn = classOf n y ∧
    ∃ b : V, (b : E) = σ y ∧ IsUnit b ∧ ∃ w, w ^ n = z / residue V b

theorem UnitValue.map {p : ∀ n : ℕ, n ≠ 0 → Classes n F}
    (σ : F →+* E) (V : ValuationSubring E)
    {z : ResidueField (V.comap σ)} (h : UnitValue p (RingHom.id F) (V.comap σ) z) :
    UnitValue p σ V (ResidueField.map (V.comapHom σ) z) := by
  let f := V.comapHom σ
  refine ⟨(map_ne_zero _).mpr h.1, fun n hn ↦ ?_⟩
  obtain ⟨y, hy, b, hb, hu, w, hw⟩ := h.2 n hn
  refine ⟨y, hy, f b, congrArg σ hb, hu.map f, ResidueField.map f w, ?_⟩
  rw [← map_pow, hw, map_div₀, ResidueField.map_residue]

end

variable {Ω K L A B : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {i : Ω →+* A} {j : Ω →+* B}
    (P : Matched φ) (H : OpenSubgroup Gal(A/K))

local notation "D" => imageFixedField φ H
local notation "F" => fixedField H.toSubgroup
local notation "V" => P.U.comap (algebraMap F A)
local notation "T" => P.W.comap (algebraMap D B)

omit [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B] in
private theorem matched_inertia (h : Aligned φ i j)
    [CharZero (ResidueField P.U)] [CharZero (ResidueField P.W)]
    [Algebra.IsAlgebraic ℚ (ResidueField P.U)] [Algebra.IsAlgebraic ℚ (ResidueField P.W)] :
    SendsInertia φ P.U P.W := by
  intro g hg
  let t : P.W.decompositionSubgroup L := ⟨φ g.val, P.decomp _ g.property⟩
  refine ⟨t, ?_, rfl⟩
  rw [← residueAction_ker, MonoidHom.mem_ker] at hg ⊢
  ext x
  apply (compareConstants i j P.U P.W).injective
  rw [h.residue_commutes P.U P.W g t rfl, hg]
  rfl

variable [CharZero (ResidueField P.U)] [CharZero (ResidueField P.W)]
    [Algebra.IsAlgebraic ℚ (ResidueField P.U)] [Algebra.IsAlgebraic ℚ (ResidueField P.W)]

/-- The residue embedding induced by the chosen constants applies simultaneously
to all units at a fixed finite level and all exponents. -/
theorem Aligned.matched_unit_values (h : Aligned φ i j) :
    ∃ τ : ResidueField T →+* ResidueField V,
      (∀ z, compareConstants i j P.U P.W (algebraMap (ResidueField T) (ResidueField P.W) z) =
        algebraMap (ResidueField V) (ResidueField P.U) (τ z)) ∧
      ∀ (x : Dˣ) (a : T), (a : D) = x → IsUnit a →
        UnitValue (fun n hn ↦ kummerClasses φ H (compareRoots i j) (h.equivariant H) n hn x)
          (RingHom.id F) V (τ (residue T a)) := by
  have := normal_residueField F P.U
  have : IsGalois (ResidueField V) (ResidueField P.U) := IsGalois.mk
  have hex (g : P.U.decompositionSubgroup F) :
      ∃ t : P.W.decompositionSubgroup D, t.val.restrictScalars L = φ (g.val.restrictScalars K) := by
    let s := g.val.restrictScalars K
    have hfix : φ s ∈ (D).fixingSubgroup := by
      apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
      exact fun x hx ↦ (mem_fixedField_iff _ _).mp hx _ ⟨s, restrict_mem H g.val, rfl⟩
    let t := (D).fixingSubgroupEquiv ⟨φ s, hfix⟩
    exact ⟨⟨t, P.decomp s g.property⟩, rfl⟩
  choose δ hδ using hex
  let e := (compareConstants i j P.U P.W).toRingHom
  have he (g : P.U.decompositionSubgroup F) (z) :
      e (residueAction D P.W (δ g) z) = residueAction F P.U g (e z) :=
    h.residue_commutes P.U P.W ⟨g.val.restrictScalars K, g.property⟩
      ⟨(δ g).val.restrictScalars L, (δ g).property⟩ (hδ g) z
  let f := algebraMap (ResidueField V) (ResidueField P.U)
  let p := e.comp (algebraMap (ResidueField T) (ResidueField P.W))
  have hf (x) : p x ∈ f.fieldRange := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    obtain ⟨g, rfl⟩ := residueAction_surjective F P.U σ
    rw [RingHom.comp_apply, ← he, AlgEquiv.commutes]
  let τ := f.rangeRestrictFieldEquiv.symm.toRingHom.comp (p.codRestrict f.fieldRange hf)
  have hτ (x) : p x = f (τ x) :=
    (f.rangeRestrictFieldEquiv_apply_symm_apply ⟨p x, hf x⟩).symm
  refine ⟨τ, hτ, fun x a ha hu ↦ ⟨(map_ne_zero τ).mpr
    ((residue_ne_zero_iff_isUnit _).mpr hu), ?_⟩⟩
  intro n hn
  have : NeZero n := ⟨hn⟩
  have hx : x ∈ (T).unitGroup :=
    ((T).mem_unitGroup_iff _).mpr (by rw [← ha]; exact ((T).valuation_eq_one_iff _).mp hu)
  obtain ⟨y, hy⟩ := (h.equivariant H n).exists_unit x
  obtain ⟨c, hc⟩ := (matched_inertia P h).unit_rep hy
    ⟨1, by rw [one_pow, mul_one]; exact hx⟩
  let r := y * c ^ n
  have hru : (V).valuation (r : F) = 1 := hc
  let b : V := ⟨r, ((V).valuation_le_one_iff _).mp hru.le⟩
  have her : classOf n y = classOf n r := by
    have hz : classOf n (c ^ n) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨c, rfl⟩
    rw [show r = y * c ^ n from rfl, map_mul, hz]
    exact (mul_one (classOf n y)).symm
  refine ⟨r, ((h.equivariant H n).equiv_apply_iff _ _).mpr (hy.replace_right her.symm),
    b, rfl, ((V).valuation_eq_one_iff _).mpr hru, ?_⟩
  obtain ⟨u, v, h₁, h₂, hp⟩ := hy.replace_right her.symm
  refine residue_quotient_pow P.U P.W δ e he τ hτ (compareRoots i j n)
    (compareConstants_root i j P.U P.W n) a b (u := u) (v := v) ?_ h₂ ?_
  · rw [ha]
    exact h₁
  intro g
  change ∃ ζ : rootsOfUnity n B,
    (δ g).val.restrictScalars L u = ζ.val.val * u ∧
      g.val.restrictScalars K v = (compareRoots i j n ζ).val.val * v
  rw [hδ]
  exact hp _ (restrict_mem H g.val)

end Nyll.NeukirchUchida.Horizontal
