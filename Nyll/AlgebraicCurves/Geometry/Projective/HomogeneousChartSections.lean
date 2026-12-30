/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.NormCast
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheafBaseScalars
import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheafLocalization
import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheafHomogeneousNumerators
import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafCoherence
import Nyll.SchemeTheory.Morphisms.AppLECongr
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum

/-!
# Homogeneous fractions on projective coordinate charts

The formulas retain the original homogeneous-localization elements and chart
restriction maps. Scalar compatibility uses the algebra induced by the same
structure morphism. Closed-immersion assumptions are local to the two lemmas
that use surjectivity or affine localization.
-/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle (rO rO_rO)

open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one)

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.ProjSpace.HomogeneousChartSections

/-- The projective structure map sends a scalar to its actual chart-localization image. -/
theorem map_appTop_π_eq_awayToSection_algebraMap (k : Type u) [CommRing k] (n : ℕ) (i : Fin (n +
  1)) (r : k) :
    (Proj (homogeneousSubmodule (Fin (n + 1)) k)).presheaf.map
        (homOfLE (le_top : Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) k) (X i) ≤ ⊤)).op
        ((ProjSpace.π k n).appTop ((Scheme.ΓSpecIso (.of k)).inv r))
      = Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) k) (X i)
          (algebraMap k (Away (homogeneousSubmodule (Fin (n + 1)) k) (X i)) r) := by
  let U := ProjSpace.standardOpen k n i
  let f := ProjSpace.π k n
  have chart := ProjSpace.projectiveChart_constToPresheaf k n i
  change f.sectionsRingMap U = _ at chart
  have res := f.sectionsRingMap_comp_map (homOfLE (le_top : U ≤ ⊤)).op
  rw [Scheme.Hom.sectionsRingMap, Scheme.Hom.appLE_top_eq_appTop] at res
  exact congrArg (fun a : CommRingCat.of k ⟶ Γ(Proj (homogeneousSubmodule (Fin (n + 1)) k),
    U) => a.hom r) (res.trans chart)

section Frac

variable {k : Type u} [CommRing k] {n : ℕ}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

/-- The original homogeneous numerator divided by a matching power of the chosen coordinate. -/
noncomputable def frac (d : ℕ) (p : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d)) (i :
  Fin (n + 1)) : Away 𝒜 (X i) :=
  HomogeneousLocalization.mk
    { deg := d
      num := ⟨p.val, p.property⟩
      den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
        (MvPolynomial.isHomogeneous_X_pow i d)⟩
      den_mem := ⟨d, rfl⟩ }

/-- The underlying localization value of the specified homogeneous fraction. -/
theorem val_frac (d : ℕ) (p : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d)) (i : Fin (n +
  1)) :
    (frac d p i).val = Localization.mk p.val (⟨MvPolynomial.X i ^ d, ⟨d, rfl⟩⟩ : Submonoid.powers
      (MvPolynomial.X i)) := rfl

/-- Addition of homogeneous numerators agrees with addition of their chart fractions. -/
theorem frac_add (d : ℕ) (p q : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d)) (i : Fin (n
  + 1)) :
    frac d (p + q) i = frac d p i + frac d q i := by
  apply HomogeneousLocalization.val_injective
  rw [val_add, val_frac, val_frac, val_frac, Localization.add_mk_self]
  rfl

/-- Scalar multiplication agrees with the original localization algebra map. -/
theorem frac_smul (d : ℕ) (c : k) (p : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d)) (i :
  Fin (n + 1)) :
    frac d (c • p) i = algebraMap k (Away 𝒜 (X i)) c * frac d p i := by
  apply HomogeneousLocalization.val_injective
  rw [val_mul, val_frac, val_frac, Stacks.SymmetricAway.val_algebraMap_eq,
    ← Localization.mk_one_eq_algebraMap,
    Localization.mk_mul, one_mul]
  congr 1
  rw [Submodule.coe_smul, MvPolynomial.smul_eq_C_mul]

end Frac

section Comp

variable {k : Type u} [CommRing k] {n : ℕ} {Z : Scheme.{u}}
  (φ : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

/-- Evaluation on the inverse image of a standard chart. -/
noncomputable def evaluateChart (i : Fin (n + 1)) :
    Away 𝒜 (X i) →+* Γ(Z, ProjSpace.pullbackChart φ i) :=
  (Proj.awayToSection 𝒜 (X i) ≫ φ.app (Proj.basicOpen 𝒜 (X i))).hom

/-- Pull a homogeneous fraction back to the corresponding chart. -/
noncomputable def pullAway (i : Fin (n + 1)) (a : Away 𝒜 (X i)) :
    Γ(Z, ProjSpace.pullbackChart φ i) := evaluateChart φ i a

/-- The chart section is the composite of the specified two ring homomorphisms. -/
theorem pullAway_eq (i : Fin (n + 1)) (a : Away 𝒜 (X i)) :
    pullAway φ i a = (φ.app (Proj.basicOpen 𝒜 (X i))) (Proj.awayToSection 𝒜 (X i) a) := rfl

/-- The chart-section map preserves addition. -/
theorem pullAway_add (i : Fin (n + 1)) (a b : Away 𝒜 (X i)) :
    pullAway φ i (a + b) = pullAway φ i a + pullAway φ i b :=
  map_add (evaluateChart φ i) a b

/-- The chart-section map preserves multiplication. -/
theorem pullAway_mul (i : Fin (n + 1)) (a b : Away 𝒜 (X i)) :
    pullAway φ i (a * b) = pullAway φ i a * pullAway φ i b :=
  map_mul (evaluateChart φ i) a b

/-- The chart-section map preserves zero. -/
theorem pullAway_zero (i : Fin (n + 1)) : pullAway φ i 0 = 0 :=
  map_zero (evaluateChart φ i)

/-- Restriction commutes with pullback to the inverse image. -/
private theorem pullRestriction {U V : (Proj 𝒜).Opens} (h : V ≤ U)
    (a : Γ(Proj 𝒜, U)) :
    rO ((TopologicalSpace.Opens.map φ.base).monotone h) ((φ.app U).hom a) =
      (φ.app V).hom (rO h a) :=
  (congrArg (fun f : Γ(Proj 𝒜, U) ⟶ Γ(Z, φ ⁻¹ᵁ V) => f.hom a)
    (φ.naturality (homOfLE h).op)).symm

/-- The degree-d transition on projective space pulls back along any morphism. -/
theorem restrictFun_pullAway_frac (d : ℕ) (p : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  d)) (i j : Fin (n + 1)) :
    rO (ProjSpace.pullbackOverlap_le_left φ i j) (pullAway φ i (frac d p i))
      = rO (ProjSpace.pullbackOverlap_le_left φ i j) (ProjSpace.frameUnit φ i j)
        ^ d
          * rO (ProjSpace.pullbackOverlap_le_right φ i j) (pullAway φ j (frac d
            p j)) := by
  let U := Proj.basicOpen 𝒜 (X i * X j)
  have hi : U ≤ ProjSpace.standardOpen k n i := by
    unfold U
    rw [Proj.basicOpen_mul]
    exact inf_le_left
  have hj : U ≤ ProjSpace.standardOpen k n j := by
    unfold U
    rw [Proj.basicOpen_mul]
    exact inf_le_right
  let s := ProjSpace.homogeneousRatioSection k n d p
  let r := ProjSpace.coordinateRatioSection k n i j
  have eq (a : Fin (n + 1)) : pullAway φ a (frac d p a) =
      φ.app (ProjSpace.standardOpen k n a) (s a) := by
    apply congrArg (fun z => φ.app _ (Proj.awayToSection 𝒜 (X a) z))
    ext
    rfl
  rw [eq, eq]
  refine (pullRestriction φ hi (s i)).trans ?_
  have trans : rO hi (s i) =
      rO hi r ^ d * rO hj (s j) :=
    ProjSpace.homogeneousRatioSection_transition k n d p i j hi hj
  rw [trans, map_mul, map_pow, ← pullRestriction φ hi r, ← pullRestriction φ hj (s j)]
  rfl

/-- The restricted scalar section uses the same structure-morphism algebra. -/
theorem pullAway_algebraMap (i : Fin (n + 1)) (c : k) {W : Z.Opens} (hW : W ≤
  ProjSpace.pullbackChart φ i) :
    rO hW (pullAway φ i (algebraMap k (Away 𝒜 (X i)) c))
      = (Scheme.TwoAffineOpenCover.algebraOfHom (φ ≫ ProjSpace.π k n) W).algebraMap c := by
  have chart := ProjSpace.projectiveChart_constToPresheaf k n i
  change (ProjSpace.π k n).sectionsRingMap (ProjSpace.standardOpen k n i) = _ at chart
  have h := φ.sectionsRingMap_comp (ProjSpace.π k n)
    (V := ProjSpace.standardOpen k n i) hW
  rw [chart] at h
  exact congrArg (fun a : CommRingCat.of k ⟶ Γ(Z, W) => a.hom c) h

end Comp

section Main

variable {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
  (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A

/-- The transition section is the image of the original coordinate ratio. -/
theorem frameUnit_eq_pullAway (i j : Fin (n + 1)) :
    ProjSpace.frameUnit ι i j = pullAway ι i (ProjSpace.ratio A n i j) := rfl

/-- A power of the graded coordinate action has the stated component formula. -/
theorem xMul_pow_apply (j : Fin (n + 1)) (k : ℕ) (f : ProjSpace.twistFam (ι ≫ ProjSpace.π A n) ι)
  (d : ℤ) (i : Fin (n + 1)) :
    (((ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).xMul j ^ k) f) d i =
      rO (inf_le_right : (⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart ι i ≤
        ProjSpace.pullbackChart ι i)
        (ProjSpace.frameUnit ι i j) ^ k * f (d - k) i := by
  induction k generalizing f with
  | zero => simp only [pow_zero, Nat.cast_zero, sub_zero, one_mul]; rfl
  | succ k ih =>
    let T := (ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).xMul j
    let u := rO (inf_le_right :
      (⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart ι i ≤ ProjSpace.pullbackChart ι i)
      (ProjSpace.frameUnit ι i j)
    erw [pow_succ, mul_apply_eq_comp]
    change ((T ^ k) (T f)) d i = _
    erw [ih (T f)]
    change u ^ k * (u * f (d - k - 1) i) = u ^ (k + 1) * f (d - ↑(k + 1 : ℕ)) i
    rw [pow_succ, mul_assoc, Nat.cast_add, Nat.cast_one, ← sub_sub]

/-- A closed immersion gives a homogeneous-fraction presentation on a chart. -/
theorem exists_eq_pullAway_mk [IsClosedImmersion ι] (j : Fin (n + 1)) (z : Γ(Z,
  ProjSpace.pullbackChart ι j)) :
    ∃ (a : ℕ) (G : MvPolynomial (Fin (n + 1)) A) (hG : G ∈ 𝒜 a),
      z = pullAway ι j (Away.mk 𝒜 (X_mem_one A n j) a G (by simpa only [nsmul_eq_mul, Nat.cast_id,
        mul_one] using hG)) := by
  let U := Proj.basicOpen 𝒜 (X j)
  obtain ⟨s, hs⟩ := ι.app_surjective U (Proj.isAffineOpen_basicOpen 𝒜 (X j)
    (X_mem_one A n j) one_pos) z
  obtain ⟨a, p, hp⟩ := ProjSpace.exists_homogeneousRatioSection A n j s
  exact ⟨a, p.val, p.property, hs.symm.trans (congrArg (ι.app U).hom hp.symm)⟩

/-- Pull back the nonvanishing locus of the ratio itself. -/
private theorem frameBasicOpen (i j : Fin (n + 1)) :
    Z.basicOpen (ProjSpace.frameUnit ι i j) = ProjSpace.pullbackOverlap ι i j := by
  refine (Scheme.preimage_basicOpen ι (ProjSpace.coordinateRatioSection A n i j)).symm.trans ?_
  rw [ProjSpace.coordinateRatioSection_basicOpen, Scheme.Hom.preimage_inf,
    ProjSpace.pullbackOverlap_eq_inf]
  rfl

/-- The nonvanishing open of a coordinate ratio lies in the other chart. -/
theorem basicOpen_frameUnit_le (i j : Fin (n + 1)) :
    Z.basicOpen (ProjSpace.frameUnit ι i j) ≤ ProjSpace.pullbackChart ι j := by
  exact (frameBasicOpen ι i j).le.trans (ProjSpace.pullbackOverlap_le_right ι i j)

/-- A vanishing overlap section is killed by a power of the transition. -/
theorem exists_pow_mul_eq_zero [IsClosedImmersion ι] (i j : Fin (n + 1)) (δ : Γ(Z,
  ProjSpace.pullbackChart ι i))
    (hδ : rO (ProjSpace.pullbackOverlap_le_left ι i j) δ = 0) :
    ∃ N : ℕ, ProjSpace.frameUnit ι i j ^ N * δ = 0 := by
  let U : Z.affineOpens := ⟨_, ProjSpace.isAffineOpen_pullbackChart ι i⟩
  let u := ProjSpace.frameUnit ι i j
  have loc := OModulePresheaf.isQuasicoherent_unit (ι ≫ ProjSpace.π A n) U u
  refine loc.2 δ ?_
  let h := (frameBasicOpen ι i j).le
  have zero := congrArg (rO h) hδ
  rw [rO_rO, map_zero] at zero
  exact zero

/-- The chart-section map preserves powers. -/
theorem pullAway_pow (i : Fin (n + 1)) (a : Away 𝒜 (X i)) (N : ℕ) :
    pullAway ι i (a ^ N) = pullAway ι i a ^ N :=
  map_pow (evaluateChart ι i) a N

/-- Transport of the degree leaves the same homogeneous fraction. -/
theorem frac_congr {d₁ d₂ : ℕ} (h : d₁ = d₂) (p : ↥(𝒜 d₁)) (i : Fin (n + 1)) :
    frac d₁ p i = frac d₂ ⟨p.val, h ▸ p.property⟩ i := by
  subst h; rfl

/-- Multiplying by a transition power shifts the actual numerator. -/
theorem frameUnit_pow_mul_pullAway_frac (i j : Fin (n + 1)) (N d : ℕ) (p : ↥(𝒜 d)) :
    ProjSpace.frameUnit ι i j ^ N * pullAway ι i (frac d p i) =
      pullAway ι i (frac (d + N) ⟨X j ^ N * p.val, by
        have h := SetLike.mul_mem_graded (SetLike.pow_mem_graded N (X_mem_one A n j)) p.property
        rwa [smul_eq_mul, mul_one, Nat.add_comm N d] at h⟩ i) := by
  rw [frameUnit_eq_pullAway, ← pullAway_pow, ← pullAway_mul]
  congr 1
  apply HomogeneousLocalization.val_injective
  rw [val_mul, val_pow, ProjSpace.ratio, HomogeneousLocalization.Away.val_mk, val_frac, val_frac,
    Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow]
  ring

end Main

end AlgebraicGeometry.ProjSpace.HomogeneousChartSections
