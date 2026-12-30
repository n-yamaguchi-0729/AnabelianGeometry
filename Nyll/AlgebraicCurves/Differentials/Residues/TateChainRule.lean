/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Tactic.Abel
public import Nyll.AlgebraicCurves.Differentials.Residues.TateCommFinite

/-! # Chain rule for the Tate pairing

On the submodule of operators of finite rank the trace is linear and
kills commutators against arbitrary operators. The Leibniz identity for
the pairing follows because the error in multiplying compressed
operators has finite rank. Testing a bilinear pairing satisfying that
identity against the dual module gives a derivation, to which one can
apply the universal property of Kähler differentials.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve KaehlerDifferential AlgebraicCurve.Place.CompletionQuotients

namespace ModularCurve.KwF4gRRTate

section Trace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem finite_range_sum {f g : Module.End K V}
    (hf : FiniteDimensional K (LinearMap.range f))
    (hg : FiniteDimensional K (LinearMap.range g)) :
    FiniteDimensional K (LinearMap.range (f + g)) := by
  have := Submodule.finiteDimensional_sup (LinearMap.range f) (LinearMap.range g)
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range f ⊔ LinearMap.range g) ?_
  rintro _ ⟨x, rfl⟩
  exact Submodule.mem_sup.mpr ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, rfl⟩

variable (K V) in
/-- Endomorphisms with finite-dimensional image. -/
def finiteOperators : Submodule K (Module.End K V) where
  carrier := {f | FiniteDimensional K (LinearMap.range f)}
  zero_mem' := by
    change FiniteDimensional K (LinearMap.range (0 : Module.End K V))
    rw [LinearMap.range_zero]
    infer_instance
  add_mem' := fun hf hg => finite_range_sum hf hg
  smul_mem' c f hf := by
    have : FiniteDimensional K (LinearMap.range f) := hf
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range f) ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨c • x, map_smul f c x⟩

/-- Trace as a linear functional, without any finiteness condition on the ambient space. -/
def operatorTrace : finiteOperators K V →ₗ[K] K where
  toFun f := @finrankTrace K V _ _ _ f.val f.property
  map_add' f g := by
    have : FiniteDimensional K (LinearMap.range f.val) := f.property
    have : FiniteDimensional K (LinearMap.range g.val) := g.property
    have : FiniteDimensional K (LinearMap.range (f.val + g.val)) := (f + g).property
    exact trace_sum_pair f.val g.val
  map_smul' c f := by
    have : FiniteDimensional K (LinearMap.range f.val) := f.property
    have : FiniteDimensional K (LinearMap.range (c • f.val)) := (c • f).property
    have inside : LinearMap.range (c • f.val) ≤ LinearMap.range f.val := by
      rintro _ ⟨x, rfl⟩
      exact ⟨c • x, map_smul _ _ _⟩
    change finrankTrace (c • f.val) = c • finrankTrace f.val
    rw [trace_in_window (LinearMap.range f.val) _ inside,
      trace_in_window (LinearMap.range f.val) f.val le_rfl, ← map_smul]; rfl

theorem finite_left_product (a : Module.End K V) (d : finiteOperators K V) :
    FiniteDimensional K (LinearMap.range (a ∘ₗ d.val)) := by
  have : FiniteDimensional K (LinearMap.range d.val) := d.property
  rw [LinearMap.range_comp]
  exact Module.Finite.map _ _

theorem finite_right_product (a : Module.End K V) (d : finiteOperators K V) :
    FiniteDimensional K (LinearMap.range (d.val ∘ₗ a)) := by
  have : FiniteDimensional K (LinearMap.range d.val) := d.property
  exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)

/-- Commutator with a finite-rank operator. -/
def finiteBracket (a : Module.End K V) (d : finiteOperators K V) : finiteOperators K V :=
  have _left := finite_left_product a d
  have _right := finite_right_product a d
  ⟨a ∘ₗ d.val - d.val ∘ₗ a, instFinDimRangeSub (a ∘ₗ d.val) (d.val ∘ₗ a)⟩

theorem trace_bracket (a : Module.End K V) (d : finiteOperators K V) :
    operatorTrace (finiteBracket a d) = 0 := by
  have _left := finite_left_product a d
  have _right := finite_right_product a d
  exact (finrankTrace_sub (a ∘ₗ d.val) (d.val ∘ₗ a)).symm.trans
    (sub_eq_zero.mpr (finrankTrace_comp_comm d.val a))

/-- Additivity only requires finiteness at the two given inputs. -/
theorem trace_of_linear_sum {U : Type*} [AddCommGroup U] [Module K U]
    (T : U →ₗ[K] Module.End K V) (x y : U)
    [hx : FiniteDimensional K (LinearMap.range (T x))]
    [hy : FiniteDimensional K (LinearMap.range (T y))] :
    ∃ h : FiniteDimensional K (LinearMap.range (T (x + y))),
      @finrankTrace K V _ _ _ (T (x + y)) h = finrankTrace (T x) + finrankTrace (T y) := by
  have both := finite_range_sum hx hy
  have h : FiniteDimensional K (LinearMap.range (T (x + y))) := by rw [map_add]; exact both
  exact ⟨h, (finrankTrace_congr (map_add T x y)).trans (trace_sum_pair _ _)⟩

end Trace

section Compression

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Compress an operator to the image of the projection. -/
def piRestrict (pA φ : V →ₗ[K] V) : Module.End K (LinearMap.range pA) :=
  pA.rangeRestrict ∘ₗ φ ∘ₗ (LinearMap.range pA).subtype

/-- Contribution to the compressed product through the complementary projection. -/
def epsRestrict (pA φ ψ : V →ₗ[K] V) : Module.End K (LinearMap.range pA) :=
  (pA.rangeRestrict ∘ₗ φ) ∘ₗ ((LinearMap.id - pA) ∘ₗ ψ ∘ₗ (LinearMap.range pA).subtype)

theorem piRestrict_comp_eq (pA φ ψ : V →ₗ[K] V) :
    piRestrict pA (φ ∘ₗ ψ) = piRestrict pA φ ∘ₗ piRestrict pA ψ + epsRestrict pA φ ψ := by
  refine LinearMap.ext fun a => Subtype.ext ?_
  change pA (φ (ψ a)) = pA (φ (pA (ψ a))) + pA (φ (ψ a - pA (ψ a)))
  rw [map_sub, map_sub]
  abel

theorem tateCommRestrict_eq_bracket (pA f g : V →ₗ[K] V) :
    tateCommRestrict pA f g
      = piRestrict pA f ∘ₗ piRestrict pA g - piRestrict pA g ∘ₗ piRestrict pA f :=
  LinearMap.ext fun _ => Subtype.ext rfl

theorem bracket_leibniz_defect {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (F G H : W →ₗ[R] W) :
    (F ∘ₗ (G ∘ₗ H) - (G ∘ₗ H) ∘ₗ F)
      - ((F ∘ₗ G) ∘ₗ H - H ∘ₗ (F ∘ₗ G))
      - ((F ∘ₗ H) ∘ₗ G - G ∘ₗ (F ∘ₗ H))
      = G ∘ₗ (F ∘ₗ H - H ∘ₗ F) - (F ∘ₗ H - H ∘ₗ F) ∘ₗ G := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
  abel

/-- Correcting for the failure of compression to preserve products requires four
commutators, each with a finite-rank factor. -/
theorem tateCommTrace_leibniz_snd (pA f g h : V →ₗ[K] V)
    (hfin_fh : FiniteDimensional K (LinearMap.range (tateCommRestrict pA f h)))
    (hfin_gh : FiniteDimensional K (LinearMap.range (epsRestrict pA g h)))
    (hfin_fg : FiniteDimensional K (LinearMap.range (epsRestrict pA f g)))
    (hfin_fh' : FiniteDimensional K (LinearMap.range (epsRestrict pA f h)))
    [hL : FiniteDimensional K (LinearMap.range (tateCommRestrict pA f (g ∘ₗ h)))]
    [hR : FiniteDimensional K (LinearMap.range (tateCommRestrict pA (f ∘ₗ g) h))]
    [hS : FiniteDimensional K (LinearMap.range (tateCommRestrict pA (f ∘ₗ h) g))] :
    tateCommTrace pA f (g ∘ₗ h)
      = tateCommTrace pA (f ∘ₗ g) h + tateCommTrace pA (f ∘ₗ h) g := by
  let X := piRestrict pA f
  let Y := piRestrict pA g
  let Z := piRestrict pA h
  let A : finiteOperators K (LinearMap.range pA) := ⟨epsRestrict pA g h, hfin_gh⟩
  let B : finiteOperators K (LinearMap.range pA) := ⟨epsRestrict pA f g, hfin_fg⟩
  let C : finiteOperators K (LinearMap.range pA) := ⟨epsRestrict pA f h, hfin_fh'⟩
  let D : finiteOperators K (LinearMap.range pA) := ⟨tateCommRestrict pA f h, hfin_fh⟩
  let L : finiteOperators K (LinearMap.range pA) :=
    ⟨tateCommRestrict pA f (g ∘ₗ h), hL⟩
  let R : finiteOperators K (LinearMap.range pA) :=
    ⟨tateCommRestrict pA (f ∘ₗ g) h, hR⟩
  let S : finiteOperators K (LinearMap.range pA) :=
    ⟨tateCommRestrict pA (f ∘ₗ h) g, hS⟩
  have defect : L = R + S + finiteBracket X A + finiteBracket Z B + finiteBracket Y C +
      finiteBracket Y D := by
    apply Subtype.ext
    change tateCommRestrict pA f (g ∘ₗ h) =
      tateCommRestrict pA (f ∘ₗ g) h + tateCommRestrict pA (f ∘ₗ h) g +
      (X ∘ₗ A.val - A.val ∘ₗ X) + (Z ∘ₗ B.val - B.val ∘ₗ Z) +
      (Y ∘ₗ C.val - C.val ∘ₗ Y) + (Y ∘ₗ D.val - D.val ∘ₗ Y)
    dsimp only [A, B, C, D, X, Y, Z]
    rw [tateCommRestrict_eq_bracket, tateCommRestrict_eq_bracket,
      tateCommRestrict_eq_bracket, tateCommRestrict_eq_bracket,
      piRestrict_comp_eq, piRestrict_comp_eq, piRestrict_comp_eq]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add, map_sub]
    abel
  change operatorTrace L = operatorTrace R + operatorTrace S
  rw [defect]
  simp only [map_add, trace_bracket, add_zero]

/-- The commutator is bilinear before taking the trace. -/
def compressionForm (p : Module.End K V) :
    Module.End K V →ₗ[K] Module.End K V →ₗ[K] Module.End K (LinearMap.range p) := by
  refine LinearMap.mk₂ K (tateCommRestrict p) ?_ ?_ ?_ ?_
  · intro f g h
    refine LinearMap.ext fun a => Subtype.ext ?_
    change tateComm p (f + g) h a = tateComm p f h a + tateComm p g h a
    simp only [tateComm_apply, LinearMap.add_apply, map_add]
    abel
  · intro c f g
    refine LinearMap.ext fun a => Subtype.ext ?_
    change tateComm p (c • f) g a = c • tateComm p f g a
    simp only [tateComm_apply, LinearMap.smul_apply, map_smul, smul_sub]
  · intro f g h
    refine LinearMap.ext fun a => Subtype.ext ?_
    change tateComm p f (g + h) a = tateComm p f g a + tateComm p f h a
    simp only [tateComm_apply, LinearMap.add_apply, map_add]
    abel
  · intro c f g
    refine LinearMap.ext fun a => Subtype.ext ?_
    change tateComm p f (c • g) a = c • tateComm p f g a
    simp only [tateComm_apply, LinearMap.smul_apply, map_smul, smul_sub]

end Compression

section Pairings

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (u : Place K F)

/-- Bilinear pairing on the completion, with the given local finite-rank estimates. -/
def pairing (hfin : KwF4gRRTateCommFinite K F) :
    u.adicCompletion →ₗ[K] u.adicCompletion →ₗ[K] K := by
  let m := (Algebra.lmul K u.adicCompletion).toLinearMap
  let C := (((compressionForm (tateProj u)).comp m).flip.comp m).flip
  let P (x y : u.adicCompletion) : finiteOperators K (LinearMap.range (tateProj u)) :=
    ⟨C x y, hfin u x y⟩
  refine LinearMap.mk₂ K (fun x y => operatorTrace (P x y)) ?_ ?_ ?_ ?_
  · intro x y z
    rw [← map_add]
    exact congrArg operatorTrace (Subtype.ext (LinearMap.congr_fun (map_add C x y) z))
  · intro c x y
    rw [← map_smul]
    exact congrArg operatorTrace (Subtype.ext (LinearMap.congr_fun (map_smul C c x) y))
  · intro x y z
    rw [← map_add]
    exact congrArg operatorTrace (Subtype.ext (map_add (C x) y z))
  · intro c x y
    rw [← map_smul]
    exact congrArg operatorTrace (Subtype.ext (map_smul (C x) c y))

theorem pairing_apply (hfin : KwF4gRRTateCommFinite K F) (x y : u.adicCompletion) :
    pairing u hfin x y = @tateRes K F _ _ _ u x y (hfin u x y) := rfl

variable [u.FiniteResidue]

theorem finiteDimensional_range_epsRestrict_lmulK (φ ψ : u.adicCompletion) :
    FiniteDimensional K (LinearMap.range
      (epsRestrict (tateProj u) (lmulK u φ) (lmulK u ψ))) := by
  have small : FiniteDimensional K (LinearMap.range
      ((LinearMap.id - tateProj u) ∘ₗ lmulK u ψ ∘ₗ (LinearMap.range (tateProj u)).subtype)) := by
    rw [range_tateProj]
    exact finiteDimensional_principalPart_range u ψ
  rw [epsRestrict, LinearMap.range_comp]
  exact Module.Finite.map _ _

theorem tateRes_leibniz_snd (hfin : KwF4gRRTateCommFinite K F)
    (f g h : u.adicCompletion) :
    pairing u hfin f (g * h) = pairing u hfin (f * g) h + pairing u hfin (f * h) g := by
  have comp (x y : u.adicCompletion) : lmulK u (x * y) = lmulK u x ∘ₗ lmulK u y :=
    LinearMap.ext fun a => mul_assoc x y a
  have right (x y z : u.adicCompletion) : FiniteDimensional K (LinearMap.range
      (tateCommRestrict (tateProj u) (lmulK u x) (lmulK u y ∘ₗ lmulK u z))) := by
    rw [← comp]
    exact hfin u _ _
  have left (x y z : u.adicCompletion) : FiniteDimensional K (LinearMap.range
      (tateCommRestrict (tateProj u) (lmulK u x ∘ₗ lmulK u y) (lmulK u z))) := by
    rw [← comp]
    exact hfin u _ _
  have a := right f g h
  have b := left f g h
  have c := left f h g
  simp only [pairing_apply, tateRes, comp]
  exact tateCommTrace_leibniz_snd _ _ _ _ (hfin u f h)
    (finiteDimensional_range_epsRestrict_lmulK u g h)
    (finiteDimensional_range_epsRestrict_lmulK u f g)
    (finiteDimensional_range_epsRestrict_lmulK u f h)

end Pairings

section Universal

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

variable {M : Type*} [AddCommGroup M] [Module K M] [Module F M] [IsScalarTower K F M] in
theorem derivation_apply_eq_diffCoeff_smul (w : Place K F) [w.DCoordGenerates]
    (δ : Derivation K F M) (g : F) :
    δ g = w.differentialCoeff (KaehlerDifferential.D K F g) • δ w.uniformizer := by
  have h := congrArg δ.liftKaehlerDifferential
    (w.differentialCoeff_smul_dCoord (D K F g)).symm
  rw [map_smul, w.dCoord_eq, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D] at h
  exact h

variable {A : Type*} [Field A] [Algebra K A] [Algebra F A] [IsScalarTower K F A]

/-- Multiplication acts on the dual by precomposition. -/
def dualMultiplication (K F A : Type*) [Field K] [Field F] [Field A]
    [Algebra K F] [Algebra K A] [Algebra F A] [IsScalarTower K F A] :
    F →+* Module.End K (Module.Dual K A) where
  toFun a := (Algebra.lmul K A (algebraMap F A a)).dualMap
  map_zero' := by
    refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
    change φ (algebraMap F A 0 * x) = 0
    rw [map_zero, zero_mul, map_zero]
  map_one' := by
    refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
    change φ (algebraMap F A 1 * x) = φ x
    rw [map_one, one_mul]
  map_add' a b := by
    refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
    change φ (algebraMap F A (a + b) * x) = φ (algebraMap F A a * x) + φ (algebraMap F A b * x)
    rw [map_add, add_mul, map_add]
  map_mul' a b := by
    refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
    change φ (algebraMap F A (a * b) * x) = φ (algebraMap F A b * (algebraMap F A a * x))
    rw [mul_comm a b, map_mul (algebraMap F A), mul_assoc]

/-- Factor any pairing with the product rule through the coefficient of the differential.
There is no requirement that the coefficient differential be nonzero. -/
theorem factor_pairing (w : Place K F) [w.DCoordGenerates]
    (P : A →ₗ[K] A →ₗ[K] K)
    (product : ∀ x y z, P x (y * z) = P (x * y) z + P (x * z) y)
    (x : A) (g : F) :
    P x (algebraMap F A g) =
      P (x * algebraMap F A (w.differentialCoeff (D K F g))) (algebraMap F A w.uniformizer) := by
  let : Module F (Module.Dual K A) := Module.compHom _ (dualMultiplication K F A)
  have : IsScalarTower K F (Module.Dual K A) := by
    apply IsScalarTower.of_algebraMap_smul
    intro c φ
    refine LinearMap.ext fun y => ?_
    change φ (algebraMap F A (algebraMap K F c) * y) = c • φ y
    rw [← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, map_smul]
  let i := (IsScalarTower.toAlgHom K F A).toLinearMap
  let δ : Derivation K F (Module.Dual K A) :=
    Derivation.mk' (P.flip.comp i) (fun a b => by
      refine LinearMap.ext fun y => ?_
      change P y (algebraMap F A (a * b)) =
        P (algebraMap F A a * y) (algebraMap F A b) + P (algebraMap F A b * y) (algebraMap F A a)
      rw [map_mul, product, mul_comm y (algebraMap F A a), mul_comm y (algebraMap F A b)])
  rw [mul_comm x]
  exact LinearMap.congr_fun (derivation_apply_eq_diffCoeff_smul w δ g) x

end Universal

section Conclusion

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

/-- Factorization of the Tate pairing in its second variable. -/
def KwF4gRRTateDerivationFactorSnd [HasPrincipalDivisors K F] [Nontrivial Ω[F⁄K]]
    (hfinF : KwF4gRRTateCommFinite K F) : Prop :=
  ∀ (w : Place K F) [w.DCoordGenerates] (x : w.adicCompletion) (g : F),
    pairing w hfinF x (algebraMap F w.adicCompletion g) =
      pairing w hfinF (x * algebraMap F w.adicCompletion (w.differentialCoeff (D K F g)))
        (algebraMap F w.adicCompletion w.uniformizer)

variable {K F}

theorem derivationFactorSnd [HasPrincipalDivisors K F] [Nontrivial Ω[F⁄K]]
    [∀ w : Place K F, w.FiniteResidue] (hfinF : KwF4gRRTateCommFinite K F) :
    KwF4gRRTateDerivationFactorSnd K F hfinF :=
  fun w _ => factor_pairing w (pairing w hfinF) (tateRes_leibniz_snd w hfinF)

variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
  [Algebra.IsIntegral E F]

theorem chainRule_of_derivationFactor
    (hfinF : KwF4gRRTateCommFinite K F)
    (hDF : ∀ [HasPrincipalDivisors K F] [Nontrivial Ω[F⁄K]],
      KwF4gRRTateDerivationFactorSnd K F hfinF) :
    KwF4gRRTateChainRule K F E hfinF := by
  intro _ _ _ _ _ v _ w _ _ x
  have h := hDF w x (algebraMap E F v.uniformizer)
  have coord : D K F (algebraMap E F v.uniformizer) = kaehlerPullback K F E v.dCoord :=
    (KaehlerDifferential.map_D K K E F v.uniformizer).symm
  rw [coord] at h
  exact h

end Conclusion

end ModularCurve.KwF4gRRTate

open ModularCurve.KwF4gRRTate in
theorem AlgebraicCurve.tateChainRule {K F : Type*} [Field K] [Field F] [Algebra K F] {E :
    Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F] [Algebra.IsIntegral E F]
      [AlgebraicCurve.HasCanonicalLocalResidueKStar K F]
        [AlgebraicCurve.HasCanonicalLocalResidueKStar K E] [∀ w : AlgebraicCurve.Place K F,
          w.FiniteResidue] (hfinF : ModularCurve.KwF4gRRTate.KwF4gRRTateCommFinite K F) :
            ModularCurve.KwF4gRRTate.KwF4gRRTateChainRule K F E hfinF :=
  chainRule_of_derivationFactor hfinF (fun {_ _} => derivationFactorSnd hfinF)

end
